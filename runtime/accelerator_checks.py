"""One stream, paired CUDA events, support regressions, analytical channel reconstruction."""
from accelerator import Model,inputs,save,root,TARGET,PREFIX
from device import torch,Selector,setup,check_idle,rejection,sample
from rational import Exact,extreme
import numpy as np
import random,math,time
dev='cuda'
def law(t):return torch.tensor(t,device=dev,dtype=torch.float64)
def check_plan(p,q,info,log,m):
    # Recover probabilities without using the selected output.
    D=1-info[0]
    cnt=int(info[1])
    rates,keep,Q=np.split(info[4:],3)
    assert cnt<=2*m and min(Q)>=0 and min(keep)>=0 and max(keep)<=1
    z=(2*m-1)/4*np.divide(p,q,out=np.zeros_like(p),where=q>0)
    z=np.minimum(z,m-1)
    l=np.minimum(z.astype(np.int64),m-2)
    w=z-l
    H=np.bincount(l,q*(1-w),minlength=m)+np.bincount(l+1,q*w,minlength=m)
    final=H.copy()
    for i,j,a,b in log[:cnt][::-1]:
        i=int(i);j=int(j)
        assert i<j and 0<=a<=1 and 0<=b<=1
        exchange=final[i]*a-final[j]*b
        final[i]-=exchange;final[j]+=exchange
    r=(2*final.cumsum()-final)*keep
    for i,j,a,b in log[:cnt]:
        i=int(i);j=int(j)
        r[i],r[j]=(1-a)*r[i]+a*r[j],b*r[i]+(1-b)*r[j]
    direct=q*((1-w)*r[l]+w*r[l+1])
    res=np.maximum(0,p-q*((1-w)*rates[l]+w*rates[l+1]))
    dcalc=max(0.,np.max(H.cumsum()**2-(H*np.arange(m)*4/(2*m-1)).cumsum()))
    e=max(abs(D-dcalc),abs(res.sum()-D),np.max(abs(H-Q)),np.max(abs(final-Q)),
          np.max(abs(res+direct-p)),abs(direct.sum()+D-1))
    assert e<1.e-10,(m,e)
    return e
def edge(s):
    random.seed(475);torch.cuda.manual_seed(514263)
    p,q=extreme()
    ids=torch.tensor([0,0],device=dev)
    rng=torch.rand(519,device=dev,dtype=torch.double)
    fail,_=s.plan(law(list(map(float,p))),law(list(map(float,q))),ids,8,rng)
    assert fail.item()==-2
    small=law([1.,float.fromhex('0x0.0000000000001p-1022')])
    z,direct=rejection(small,small,ids+1,rng.fill_(.99))
    assert z.item()==1 and direct.item()
    x=law([0.,.25,0.,.75,0.])
    assert sample(x,law([0.,.25,math.nextafter(.25,0.),math.nextafter(1.,0.)])).tolist()==[1,3,1,3]
    cases=0;err=0;dup=0;diff=0
    A=[([0,1,1],[1,2,1]),([3,6,10,14,17],[1]*5),([1,1,1],[1,1,1]),
       ([2,0,1],[0,1,0]),([0,0,1],[1,1,0]),([1,0],[1,0])]
    trace=torch.empty(256,4,device=dev,dtype=torch.double)
    for a,b in A:
        for m in (3,8,32,128):
            exact=Exact(a,b,m)
            val,_=exact.enumerate()
            p=law(list(map(float,exact.p)));q=law(list(map(float,exact.q)))
            for i in range(len(b)):
                for j in range(len(b)):
                    if not b[i]*b[j]:continue
                    ids=torch.tensor([i,j],device=dev)
                    rng.uniform_()
                    v,dr,info=s.pick(p,q,ids,m,rng,trace)
                    assert v.item()>=0 and a[v.item()]>0 and abs(info[0].item()-float(val))<1.e-10
                    if dr.item():assert v.item() in [i,j]
                    err=max(err,check_plan(p.cpu().numpy(),q.cpu().numpy(),info.cpu().numpy(),trace.cpu().numpy(),m))
                    cases+=1;dup+=int(i==j);diff+=int(i==j and info[2].item()!=info[3].item())
    print('Edge calls, duplicates, duplicates differently marked, maximum discrepancy:',cases,dup,diff,err,flush=True)
    assert diff>0
    for m in (3,8,32,128):
        for j in range(1,m):
            x=j/(2*m-1)
            for t in (math.nextafter(x,0.),x,math.nextafter(x,1.)):
                p=law([t,1-t]);q=law([.25,.75]);ids=torch.tensor([0,1],device=dev)
                _,info=s.plan(p,q,ids,m,rng,trace)
                err=max(err,check_plan(p.cpu().numpy(),q.cpu().numpy(),info.cpu().numpy(),trace.cpu().numpy(),m))
    print('501 knot-neighbor checks, largest discrepancy including edge cases',err,flush=True)
def paired(s):
    keys=['rrs','labels8','labels32','labels128']
    L=Model(TARGET);S=Model(1)
    n=50257
    p=torch.full((n,),1/n,dtype=torch.double,device=dev);q=p.clone()
    ids=torch.tensor([0,1],device=dev)
    coins=torch.rand(519,device=dev,dtype=torch.double)
    def call(k):
        if k=='rrs':return rejection(p,q,ids,coins)
        return s.pick(p,q,ids,int(k[6:]),coins)
    graphs={};outputs={}
    for k in keys:
        for _ in range(4):call(k)
        g=torch.cuda.CUDAGraph()
        with torch.cuda.graph(g,stream=torch.cuda.current_stream()):outputs[k]=call(k)
        g.replay();graphs[k]=g
    torch.cuda.synchronize()
    rng=random.Random(131313)
    torch.cuda.manual_seed(7593)
    rows=[];trace=p.new_empty(256,4)
    timers=[(torch.cuda.Event(enable_timing=True),torch.cuda.Event(enable_timing=True)) for _ in range(32)]
    for start,end in timers:start.record();end.record()
    for u,t in enumerate(inputs()):
        check_idle()
        seq=t.copy()
        for j in range(16):
            p.copy_(L.law(seq));q.copy_(S.law(seq))
            seq.append(sample(p,torch.rand(1,device=dev,dtype=torch.double)).item())
            assert seq[-1]>=0
            a=p.cpu().numpy();b=q.cpu().numpy()
            idx=np.flatnonzero(b>0)
            idx=idx[np.argsort(a[idx]/b[idx])]
            opt=1-max(0.,(b[idx].cumsum()**2-a[idx].cumsum()).max())
            residual=np.maximum(a-b,0)
            rr=1-np.maximum(0,residual-residual.sum()*b).sum()
            bat=torch.rand(9,519,dtype=torch.double,device=dev)
            pairs=sample(q,bat[:,516:518].contiguous())
            rates={'rrs':rr};errors={'rrs':0.}
            for k in keys[1:]:
                m=int(k[6:])
                _,inf=s.plan(p,q,pairs[0],m,bat[0],trace)
                info=inf.cpu().numpy();rates[k]=info[0]
                errors[k]=check_plan(a,b,info,trace.cpu().numpy(),m)
                assert -1.e-10<=opt-rates[k]<=1/(2*m-1)**2+1.e-10
            recorded=[];decisions=[]
            for h in range(9):
                ids.copy_(pairs[h]);coins.copy_(bat[h])
                order=keys.copy();rng.shuffle(order)
                for k in order:
                    if h==0:graphs[k].replay();continue
                    start,end=timers[len(recorded)]
                    start.record();graphs[k].replay();end.record()
                    z,ok=outputs[k][:2]
                    decisions.append(torch.cat([z,ok.long(),ids]))
                    recorded.append((k,h,start,end))
            results=torch.stack(decisions).cpu().tolist()
            for (k,h,start,end),(z,d,i1,i2) in zip(recorded,results):
                assert 0<=z<n and a[z]>0 and (not d or z in [i1,i2])
                rows.append(dict(prompt=u,offset=j,rep=h,method=k,opt=opt,direct_rate=rates[k],error=errors[k],
                  direct=d,hit=int(z in [i1,i2]),duplicate=int(i1==i2),us=1000*start.elapsed_time(end)))
        time.sleep(.05)
    save(PREFIX+'_paired.csv',rows)
    for k in keys:
        group=[r for r in rows if r['method']==k]
        print(k,len(group),'mean rate, max error, mean us, median us',np.mean([r['direct_rate'] for r in group]),
              max(r['error'] for r in group),np.mean([r['us'] for r in group]),np.median([r['us'] for r in group]))
if __name__=='__main__':
    setup()
    with torch.cuda.stream(torch.cuda.Stream()):
        s=Selector()
        edge(s);paired(s)
        print('maximum allocated MiB',torch.cuda.max_memory_allocated()/2**20)
