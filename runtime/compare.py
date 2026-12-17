"""Paired CPU follow-up. Regenerate the 128 histories from paired.csv, including RNG consumption."""
import csv,random,time,sys
from verify import root,np,sel,ref,pick
from bench import prompts,save,generate,sample,law,encode,Neo
from verify import exact,baseline
def observations(L,S):
    with (root/'paired.csv').open(newline='',encoding='utf8') as f: prior=list(csv.DictReader(f))
    assert len(prior)==128
    rng=random.Random(71951); schedule=random.Random(829193)
    rows=[]
    for i,t in enumerate(prompts):
        ids=encode(t);L.end=S.end=0
        for j in range(16):
            p=law(L.step(ids[L.end:])[0]);q=law(S.step(ids[S.end:])[0])
            ids.append(sample(p,rng))
            old=prior[16*i+j]
            assert (i,j)==(int(old['prompt']),int(old['offset']))
            checks={'opt':exact(p,q),'rrs':baseline(p,q)}
            meth={'rrs':(0,sel),'ref8':(8,ref),'ref32':(32,ref),'new8':(8,sel),'new32':(32,sel)}
            for rep in range(9):
                x=sample(q,rng);y=sample(q,rng);seed=rng.getrandbits(64)
                prior_order=[0,32];rng.shuffle(prior_order)
                order=list(meth);schedule.shuffle(order)
                match={}
                for ix,key in enumerate(order):
                    m,fn=meth[key]
                    tick=time.perf_counter_ns()
                    z,info=pick(p,q,x,y,m,seed,fn)
                    usec=(time.perf_counter_ns()-tick)/1000
                    if m:
                        checks['m'+str(m)]=info[0]
                        record=(z,int(info[1]),info[0])
                        if m in match:assert record==match[m],(m,i,j,rep,record,match[m])
                        match[m]=record
                    if rep:rows.append(dict(prompt=i,offset=j,rep=rep,order=ix,method=key,
                        duplicate=int(x==y),direct=int(info[1]),hit=int(z in (x,y)),
                        direct_rate=info[0] if m else checks['rrs'],us=usec))
            err=max(abs(v-float(old[k])) for k,v in checks.items())
            assert err<2.e-10,(i,j,err)
        time.sleep(.10)
    save('matched.csv',rows)
    print('Replayed all 128 contexts. Identical reference/fast decisions for both budgets, including warmups.',flush=True)
def runs(L,S):
    rows=[];schedule=random.Random(15791)
    methods=['AR','rrs','labels8','labels32','greedy']
    for mode in methods:generate(L,S,prompts[0],mode,78,6)
    for rep in range(3):
        for i,prompt in enumerate(prompts):
            queue=methods.copy();schedule.shuffle(queue)
            for rank,mode in enumerate(queue):
                row=generate(L,S,prompt,mode,37261+i+100*rep,40)
                rows.append(dict(rep=rep,prompt=i,rank=rank,**row))
                time.sleep(.15)
        print('completed generation block',rep,flush=True)
    save('followup.csv',rows)
if __name__=='__main__':
    a,b=Neo(8),Neo(1)
    observations(a,b)
    if 'timings' in sys.argv:runs(a,b)
