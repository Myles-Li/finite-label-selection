"""Depth-one GPU decoding, one graph replay and one small host read per round."""
from device import root,torch,setup,check_idle,sample,rejection,Selector
import torch.nn.functional as F
import json,math,hashlib,re,random,time,csv,sys,struct
from pathlib import Path
from fetch import weights,valid
MAX=80
DEVICE='cuda:0'
TARGET=28 if '--larger' in sys.argv else 8
PREFIX='gpu28' if TARGET==28 else 'gpu'
prompts=["Once upon a time there was a little","Mia looked out the window and saw",
"The dog found a red ball in the","One day a little bird flew into",
"Tom wanted to help his friend but","The children ran to the park and",
"Lucy was very happy because","When the sun went down the little"]
def inputs():
    path=root/'cache/1-tokenizer.json'
    assert valid(path,'f53f61f36fdd6a4a52266aacfe6dde49575eaf65')
    tok=json.loads(path.read_bytes())['model']
    vocab=tok['vocab']
    merge={tuple(k.split()):i for i,k in enumerate(tok['merges'])}
    ans=[]
    for s in prompts:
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
            ids.extend(vocab[x] for x in a)
        ans.append(ids)
    return ans
def save(name,rows):
    with (root/name).open('w',encoding='utf8',newline='') as f:
        w=csv.DictWriter(f,fieldnames=rows[0]);w.writeheader();w.writerows(rows)
class Model:
    def __init__(self,n,device=DEVICE):
        path=root/'cache'/f'{n}-pytorch_model.bin'
        assert valid(path,weights[n][1])
        c=json.loads((root/'cache'/f'{n}-config.json').read_bytes())
        self.h=h=c['num_heads'];self.d=d=c['hidden_size'];self.device=device
        assert c['window_size']>=MAX and c['num_layers']==8 and c['activation_function']=='gelu_new'
        sd=torch.load(path,weights_only=True,map_location='cpu',mmap=True)
        w={k.removeprefix('transformer.'):v.to(device) for k,v in sd.items()
             if not k.endswith(('attention.bias','masked_bias'))}
        self.w=w
        self.kv=torch.zeros((8,2,h,MAX,d//h),device=device)
        self.arange=torch.arange(MAX,device=device)
        self.seq=[]
        for l in range(8):
            u={k.split('.',2)[2]:b for k,b in w.items() if k.startswith(f'h.{l}.')}
            u['qkv']=torch.cat([u['attn.attention.'+j+'_proj.weight'] for j in 'qkv'])
            self.seq.append(u)
    def norm(self,x,u,name):
        return F.layer_norm(x,(self.d,),u[name+'.weight'],u[name+'.bias'],1.e-5)
    def fwd(self,ids,slots,tree=False,emit=True):
        d=self.d;h=self.h;n=len(ids)
        pos=slots.clamp_max(slots[0:1]+1) if tree else slots
        x=self.w['wte.weight'].index_select(0,ids)+self.w['wpe.weight'].index_select(0,pos)
        # With a tree, a sibling sees only the common prefix and itself.
        mask=(self.arange[None,:]>slots[:,None]) if not tree else (
            (self.arange[None,:]>slots[0:1]) & (self.arange[None,:]!=slots[:,None]))
        for l,u in enumerate(self.seq):
            z=self.norm(x,u,'ln_1')
            q,k,v=F.linear(z,u['qkv']).view(n,3,h,d//h).permute(1,2,0,3).unbind(0)
            K,V=self.kv[l].unbind(0)
            K.index_copy_(1,slots,k);V.index_copy_(1,slots,v)
            att=(q@K.transpose(1,2)).masked_fill_(mask,-math.inf)
            z=(att.softmax(-1)@V).transpose(0,1).reshape(n,d)
            x=x+F.linear(z,u['attn.attention.out_proj.weight'],u['attn.attention.out_proj.bias'])
            z=self.norm(x,u,'ln_2')
            z=F.gelu(F.linear(z,u['mlp.c_fc.weight'],u['mlp.c_fc.bias']),approximate='tanh')
            x=x+F.linear(z,u['mlp.c_proj.weight'],u['mlp.c_proj.bias'])
        if emit:
            x=self.norm(x if tree else x[-1:],self.w,'ln_f')
            return F.linear(x,self.w.get('lm_head.weight',self.w['wte.weight']))
    def law(self,ids):
        seq=torch.tensor(ids,device=self.device)
        return self.fwd(seq,self.arange[:len(ids)])[0].double().softmax(0)
    def commit(self,t,which):
        src=self.kv.index_select(3,t+1+which.long())
        self.kv.index_copy_(3,t+1,src)
def categorical(logits):return logits.double().softmax(-1)
class Decoder:
    def __init__(self):
        self.target=Model(TARGET);self.draft=Model(1);self.selector=Selector()
        self.state=torch.zeros(4,dtype=torch.long,device=DEVICE)
        self.ids=torch.zeros(MAX,dtype=torch.long,device=DEVICE)
        self.idx=torch.arange(3,device=DEVICE)
        self.tape=torch.zeros_like(self.ids)
        self.graphs={}
    def prefill(self,start,mode):
        n=len(start)
        self.ids[:n].copy_(start)
        self.state.zero_();self.state[0:1].fill_(n-1)
        self.target.fwd(start[:-1],self.target.arange[:n-1],emit=False)
        if mode!='AR':self.draft.fwd(start[:-2],self.draft.arange[:n-2],emit=False)
    def step(self,mode):
        L,S,ids=self.target,self.draft,self.ids
        t=self.state[:1];last=ids.index_select(0,t)
        if mode=='AR':
            law=categorical(L.fwd(last,t)[0])
            z=sample(law,torch.rand(1,device=DEVICE,dtype=torch.double))
            safe=z.clamp_min(0)
            self.state[3:4].add_((z<0)|(law.gather(0,safe)<=0))
            ids.index_copy_(0,t+1,safe)
            t.add_(1);return
        # Recompute at most one draft-prefix token when the previous round missed.
        ds=t-1+self.idx[:2]
        q=categorical(S.fwd(ids.index_select(0,ds),ds)[0])
        coins=torch.rand(519,device=DEVICE,dtype=torch.double)
        if mode=='greedy':
            fixed=q.argmax().reshape(1)
            q.scatter_(0,fixed,0.);q.div_(q.sum())
            drafts=torch.cat([sample(q,coins[516:517]),fixed])
        else:drafts=sample(q,coins[516:517 if mode=='one' else 518])
        self.state[3:4].add_((drafts<0).any())
        drafts=drafts.clamp_min_(0)
        tree=torch.cat([last,drafts])
        logits=L.fwd(tree,t+self.idx[:len(tree)],tree=True)
        if mode=='replay':
            # Diagnostic only. This is a frozen trace, never an admissible verifier.
            safe=self.tape.index_select(0,t+1)
            direct=torch.zeros_like(safe,dtype=torch.bool)
        else:
            p=categorical(logits[0])
            if mode.startswith('labels'):
                z,direct,_=self.selector.pick(p,q,drafts,int(mode[6:]),coins)
            else:z,direct=rejection(p,q,drafts[:1] if mode=='greedy' else drafts,coins)
            safe=z.clamp_min(0)
            self.state[3:4].add_((z<0)|(p.gather(0,safe)<=0))
        hit=(drafts==safe).any().reshape(1)
        w=((drafts[:1]!=safe)&hit).long()
        if len(drafts)>1:L.commit(t,w)
        bonus=sample(categorical(logits.index_select(0,w+1)[0]),coins[518:519])
        self.state[3:4].add_((bonus<0)&hit)
        ids.index_copy_(0,t+1,safe);ids.index_copy_(0,t+2,bonus.clamp_min(0))
        self.state[1:2].add_(hit);self.state[2:3].add_(direct)
        t.add_(hit.long()+1)
    def capture(self,modes):
        start=torch.tensor(inputs()[0],device=DEVICE)
        for mode in modes:
            g=torch.cuda.CUDAGraph()
            for _ in range(3):
                self.prefill(start,mode);self.step(mode)
            self.prefill(start,mode)
            with torch.cuda.graph(g,stream=torch.cuda.current_stream()):self.step(mode)
            self.prefill(start,mode);g.replay()
            assert self.state[3].item()==0
            self.graphs[mode]=g
    def generate(self,ids,mode,seed,length=40):
        assert len(ids)+length+2<MAX and len(ids)>=3
        start=torch.tensor(ids,device=DEVICE)
        torch.cuda.manual_seed(seed)
        torch.cuda.synchronize()
        t0=time.perf_counter_ns()
        self.prefill(start,mode)
        left=length;rounds=tries=0
        while left:
            how='AR' if left==1 else mode
            self.graphs[how].replay()
            prev=left;left=len(ids)+length-1-self.state[0].item()
            assert prev-left in (1,2) and left>=0
            rounds+=1;tries+=int(how!='AR')
        y=self.ids[len(ids):len(ids)+length].cpu().tolist()
        torch.cuda.synchronize()
        duration=(time.perf_counter_ns()-t0)/1.e6
        _,hits,direct,bad=self.state.cpu().tolist()
        assert bad==0 and rounds+hits==length and direct<=hits<=tries
        return dict(mode=mode,seed=seed,tokens=length,ms=duration,calls=rounds,attempts=tries,
            hits=hits,direct=direct,eos=y.count(50256),digest=hashlib.sha256(struct.pack('<'+'i'*length,*y)).hexdigest()[:16])

def test_cache(model):
    errors=[]
    for seq in inputs():
        for a,b in [(3797,6512),(3797,3797)]:
            start=torch.tensor(seq,device=DEVICE);k=len(seq)-1
            for w in [0,1]:
                model.fwd(start[:-1],model.arange[:k],emit=False)
                ans=model.fwd(torch.tensor([seq[-1],a,b],device=DEVICE),model.arange[k:k+3],True)
                model.commit(model.arange[k:k+1],torch.tensor([w],device=DEVICE))
                nxt=model.fwd(torch.tensor([13],device=DEVICE),model.arange[k+2:k+3])[0]
                for log,history in zip([*ans,nxt],[seq,seq+[a],seq+[b],seq+[[a,b][w],13]]):
                    errors.append((categorical(log)-model.law(history)).abs().sum().item()*.5)
    assert max(errors)<1.e-4
    return max(errors)
modes=['AR','one','rrs','labels8','labels32','labels128','greedy']
def main():
    g=Decoder()
    print('target',TARGET,'device cache max TV',test_cache(g.target),test_cache(g.draft),flush=True)
    g.capture(modes)
    print('graphs ready',torch.cuda.max_memory_allocated(),flush=True)
    for m in modes:
        row=g.generate(inputs()[0],m,128,12)
        other=g.generate(inputs()[0],m,128,12)
        print(m,row['ms'],row['hits'],row['digest']==other['digest'],flush=True)
    if TARGET==8:
        check_idle()
        repeated=[g.generate(inputs()[7],'labels32',37368)['digest'] for _ in range(20)]
        assert len(set(repeated))==1
        print('fixed-order histogram: 20 identical traces',repeated[0],flush=True)
    if 'timings' in sys.argv:
        data=[];shuff=random.Random(19289)
        for rep in range(3):
            for i,ids in enumerate(inputs()):
                check_idle()
                order=modes.copy();shuff.shuffle(order)
                for j,m in enumerate(order):
                    data.append(dict(rep=rep,prompt=i,rank=j,**g.generate(ids,m,37261+i+100*rep)))
                time.sleep(.05)
            print('block',rep,flush=True)
        save(PREFIX+'_runs.csv',data)
        for m in modes:
            rows=[r for r in data if r['mode']==m]
            print(m,960000/sum(r['ms'] for r in rows),sum(r['hits'] for r in rows))
    print('memory MiB allocated/reserved',torch.cuda.max_memory_allocated()/2**20,torch.cuda.max_memory_reserved()/2**20)
if __name__=='__main__':
    setup()
    with torch.cuda.stream(torch.cuda.Stream()):main()
