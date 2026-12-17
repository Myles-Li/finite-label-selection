"""One CPU thread, batch one, fixed length, target tree, independent bonus, and a shared-prefix audit."""
from model import Neo,encode,law,cache_test,torch
from verify import np,root,pick,audit,exact,baseline
import time,csv,random,hashlib,sys,struct
now=time.perf_counter_ns
prompts=[
"Once upon a time there was a little",
"Mia looked out the window and saw",
"The dog found a red ball in the",
"One day a little bird flew into",
"Tom wanted to help his friend but",
"The children ran to the park and",
"Lucy was very happy because",
"When the sun went down the little",
]
modes=['AR','one','rrs','labels32','greedy']
def save(name,rows):
    with (root/name).open('w',encoding='utf8',newline='') as f:
        w=csv.DictWriter(f,fieldnames=rows[0])
        w.writeheader();w.writerows(rows)
def sample(p,rng):
    return pick(p,p,0,0,-1,rng.getrandbits(64))[0]
def generate(L,S,prompt,mode,seed,length):
    rng=random.Random(seed)
    ids=encode(prompt)
    full=ids.copy()
    start=now()
    L.end=S.end=0
    L.step(ids[:-1],emit=False)
    prefix=now()-start
    calls=hits=direct=attempts=bonus=0
    qtime=ttime=selecttime=0
    while len(full)<len(ids)+length:
        assert L.end==len(full)-1
        last=full[-1:]
        calls+=1
        t=now()
        if mode=='AR' or len(full)+1==len(ids)+length:
            p=law(L.step(last)[0])
            z=sample(p,rng)
            full.append(z)
            ttime+=now()-t
            continue
        attempts+=1
        q=law(S.step(full[S.end:])[0])
        if mode=='greedy':
            fixed=int(q.argmax())
            q[fixed]=0.;q/=q.sum()
            draft=[sample(q,rng),fixed]
        else:
            draft=[sample(q,rng) for _ in range(1 if mode=='one' else 2)]
        u=now()
        branches=list(dict.fromkeys(draft))
        out=L.step(last+branches,tree=True)
        p=law(out[0])
        v=now()
        x=draft[0];y=draft[1] if mode in ('rrs','labels8','labels32') else -1
        z,info=pick(p,q,x,y,int(mode[6:]) if mode.startswith('labels') else 0,rng.getrandbits(64))
        direct+=int(info[1])
        full.append(z)
        if z in branches:
            b=branches.index(z)
            hits+=1;L.commit(b)
            full.append(sample(law(out[b+1]),rng))
            bonus+=1
        qtime+=u-t;ttime+=v-u;selecttime+=now()-v
    elapsed=now()-start
    ids_out=full[len(ids):]
    assert len(ids_out)==length==calls+bonus
    digest=hashlib.sha256(struct.pack('<'+'i'*length,*ids_out)).hexdigest()[:16]
    return dict(mode=mode,seed=seed,tokens=length,ms=elapsed/1e6,prefix_ms=prefix/1e6,
            draft_ms=qtime/1e6,target_ms=ttime/1e6,post_ms=selecttime/1e6,
            calls=calls,attempts=attempts,hits=hits,direct=direct,eos=ids_out.count(50256),digest=digest)

def paired(L,S):
    # Fixed AR contexts. Both verifiers see the exact same two IID draws.
    rows=[];rng=random.Random(71951)
    for i,t in enumerate(prompts):
        ids=encode(t);L.end=S.end=0
        for j in range(16):
            p=law(L.step(ids[L.end:])[0]);q=law(S.step(ids[S.end:])[0])
            ids.append(sample(p,rng))
            opt=exact(p,q);rrs=baseline(p,q)
            h=int(q.argmax());w=q.copy();w[h]=0.;w/=w.sum()
            row=dict(prompt=i,offset=j,one=np.minimum(p,q).sum(),rrs=rrs,opt=opt,greedy=p[h]+np.minimum(p,w).sum())
            for m in (3,8,32,128):
                row['m'+str(m)]=pick(p,q,h,h,m,0)[1][0]
                assert -2e-10<=opt-row['m'+str(m)]<=1/(2*m-1)**2+2e-10
            row['error']=audit(p,q,32)[0]
            stats={a:[] for a in [0,32]}
            for rep in range(9):
                x=sample(q,rng);y=sample(q,rng);seed=rng.getrandbits(64)
                order=[0,32];rng.shuffle(order)
                for m in order:
                    a=now()
                    z,_=pick(p,q,x,y,m,seed)
                    dt=now()-a
                    if rep:stats[m].append(dt/1000)
            for m in stats:row['us'+str(m)]=np.mean(stats[m])
            rows.append(row)
        time.sleep(.1)
    save('paired.csv',rows)
    print('paired',len(rows),{k:round(np.mean([r[k] for r in rows]),9) for k in rows[0] if k not in ['prompt','offset']},flush=True)
    print('max err',max(r['error'] for r in rows),'max gap',max(r['opt']-r['m32'] for r in rows),flush=True)
def main():
    L,S=Neo(8),Neo(1)
    print(torch.__version__,torch.get_num_threads(),torch.get_num_interop_threads(),flush=True)
    print('cache max TV',*[max(cache_test(m,encode(t)) for t in prompts) for m in [L,S]],flush=True)
    for mode in modes:generate(L,S,prompts[0],mode,78,6)
    if 'quick' in sys.argv:
        for mode in modes:print(generate(L,S,prompts[0],mode,369,20))
        return
    if 'paired' in sys.argv:
        paired(L,S);return
    rows=[];shuffler=random.Random(514823)
    for rep in range(3):
        for i,prompt in enumerate(prompts):
            queue=modes.copy();shuffler.shuffle(queue)
            for rank,mode in enumerate(queue):
                row=generate(L,S,prompt,mode,37261+i+100*rep,40)
                rows.append(dict(rep=rep,prompt=i,rank=rank,**row))
                time.sleep(.09)
            print(rep,i,[round(r['ms'],1) for r in rows[-len(queue):]],flush=True)
        save('runs.csv',rows)
    for m in modes:
        sub=[r for r in rows if r['mode']==m]
        print(m,round(sum(r['tokens'] for r in sub)*1000/sum(r['ms'] for r in sub),2),'tokens/s',sum(r['calls'] for r in sub),'target calls')
if __name__=='__main__':main()
