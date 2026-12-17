"""CPU-only GPT-Neo forward pass for short contexts and a depth-one sibling mask."""
from verify import root,np
import torch,json,math,re
import torch.nn.functional as F
from fetch import valid,weights
torch.set_num_threads(1)
torch.set_num_interop_threads(1)
torch.set_grad_enabled(False)
assert torch.version.cuda is None, "Tested only with the CPU-only PyTorch distribution."
assert torch.get_num_threads()==torch.get_num_interop_threads()==1
class Neo:
    def __init__(self,n):
        p=root/'cache'/f'{n}-pytorch_model.bin'
        assert valid(p,weights[n][1])
        c=json.loads((root/'cache'/f'{n}-config.json').read_bytes())
        self.size=d=c['hidden_size']
        self.h=c['num_heads']
        self.L=c['num_layers']
        assert self.L==8 and c['window_size']>=192 and c['activation_function']=='gelu_new'
        self.sd=w=torch.load(p,weights_only=True,map_location='cpu',mmap=True)
        self.emb=w['transformer.wte.weight']
        self.out=w.get('lm_head.weight',self.emb)
        self.pos=w['transformer.wpe.weight']
        self.kv=torch.empty((self.L,2,self.h,192,d//self.h))
        self.seq=[];self.end=0
        for l in range(self.L):
            u={a.split('.',3)[-1]:b for a,b in w.items() if a.startswith(f'transformer.h.{l}.')}
            u['qkv']=torch.cat([u['attn.attention.'+j+'_proj.weight'] for j in 'qkv'])
            self.seq.append(u)
        self.low=torch.triu(torch.ones((192,192),dtype=torch.bool),diagonal=1)
        self.branch=torch.tensor([[0,1,1],[0,0,1],[0,1,0]],dtype=torch.bool)
    def norm(self,x,w,name):
        return F.layer_norm(x,(self.size,),w[name+'.weight'],w[name+'.bias'],1.e-5)
    def step(self,ids,tree=False,emit=True):
        n=len(ids);a=self.end;b=a+n;h=self.h;d=self.size
        assert n>0 and b<=192 and (not tree or 2<=n<=3)
        pos=self.pos[a:b] if not tree else self.pos[[a]+[a+1]*(n-1)]
        x=self.emb[ids]+pos
        mask=self.branch[:n,:n] if tree else self.low[:n,:n]
        for l,u in enumerate(self.seq):
            z=self.norm(x,u,'ln_1')
            q,k,v=F.linear(z,u['qkv']).view(n,3,h,d//h).permute(1,2,0,3).unbind(0)
            K,V=self.kv[l].unbind(0)
            K[:,a:b].copy_(k);V[:,a:b].copy_(v)
            att=q@K[:,:b].transpose(-2,-1)
            if n>1:att[:,:,a:].masked_fill_(mask,-math.inf)
            z=(att.softmax(-1)@V[:,:b]).transpose(0,1).reshape(n,d)
            x=x+F.linear(z,u['attn.attention.out_proj.weight'],u['attn.attention.out_proj.bias'])
            z=self.norm(x,u,'ln_2')
            z=F.gelu(F.linear(z,u['mlp.c_fc.weight'],u['mlp.c_fc.bias']),approximate='tanh')
            x=x+F.linear(z,u['mlp.c_proj.weight'],u['mlp.c_proj.bias'])
        self.end=a+1 if tree else b
        if emit:
            x=self.norm(x if tree else x[-1:],self.sd,'transformer.ln_f')
            return F.linear(x,self.out)
    def commit(self,branch):
        assert branch in [0,1]
        if branch==1:self.kv[:,:,:,self.end].copy_(self.kv[:,:,:,self.end+1])
        self.end+=1
    def reference(self,tokens):
        # Full unbatched pass. No cache, separate projections, explicit GELU formula.
        n=len(tokens);h=self.h;d=self.size
        x=self.emb[tokens]+self.pos[:n]
        for u in self.seq:
            z=self.norm(x,u,'ln_1')
            q,k,v=[F.linear(z,u['attn.attention.'+j+'_proj.weight']).view(n,h,d//h).transpose(0,1) for j in 'qkv']
            mask=u['attn.attention.bias'][0,0,:n,:n].bool()
            y=((q@k.transpose(1,2)).masked_fill(~mask,-math.inf).softmax(-1)@v).transpose(0,1).reshape(n,d)
            x=x+F.linear(y,u['attn.attention.out_proj.weight'],u['attn.attention.out_proj.bias'])
            z=F.linear(self.norm(x,u,'ln_2'),u['mlp.c_fc.weight'],u['mlp.c_fc.bias'])
            z=.5*z*(1+torch.tanh(math.sqrt(2/math.pi)*(z+.044715*z**3)))
            x=x+F.linear(z,u['mlp.c_proj.weight'],u['mlp.c_proj.bias'])
        return F.linear(self.norm(x[-1:],self.sd,'transformer.ln_f'),self.out)[0]

tokfile=root/'cache'/'1-tokenizer.json'
assert valid(tokfile,'f53f61f36fdd6a4a52266aacfe6dde49575eaf65')
tok=json.loads(tokfile.read_bytes())['model']
vocab=tok['vocab']
merge={tuple(k.split()):i for i,k in enumerate(tok['merges'])}
def encode(s):
    assert re.fullmatch(r'[A-Za-z .,?!]+',s) and '  ' not in s
    ids=[]
    for t in re.findall(r' ?[A-Za-z]+| ?[.,?!]+',s):
        a=list(t.replace(' ','Ġ'))
        while len(a)>1:
            pair=min(zip(a,a[1:]),key=lambda z:merge.get(z,10**9))
            if pair not in merge:break
            b=[];i=0
            while i<len(a):
                if tuple(a[i:i+2])==pair:b.append(''.join(pair));i+=2
                else:b.append(a[i]);i+=1
            a=b
        ids.extend(vocab[j] for j in a)
    return ids
def law(logits):
    return logits.double().softmax(-1).numpy()
def cache_test(model,ids):
    errors=[]
    for j in [0,1]:
        model.end=0
        model.step(ids[:-1],emit=False)
        suffix=[vocab['Ġcat'],vocab['Ġbird']]
        u=model.step(ids[-1:]+suffix,tree=True)
        for logits,tokens in zip(u,[ids,ids+suffix[:1],ids+suffix[1:]]):
            errors.append(float(abs(law(logits)-law(model.reference(tokens))).sum()*.5))
        model.commit(j)
        nxt=model.step([vocab['.']])[0]
        errors.append(float(abs(law(nxt)-law(model.reference(ids+[suffix[j],vocab['.']]))).sum()*.5))
    assert max(errors)<1e-4,errors
    model.end=0
    return max(errors)
if __name__=='__main__':
    for n in [1,8]:
        m=Neo(n)
        ids=encode("Once upon a time there was a little")
        print(n,ids,cache_test(m,ids))
        for _ in range(12):ids.append(int(m.step(ids[m.end:])[0].argmax()))
        rev={v:k for k,v in vocab.items()}
        print(''.join(rev[j] for j in ids).replace('Ġ',' '))
