"""Independent checks for the DLL and common comparisons on fixed probability tables."""
import ctypes as c
import os,sys
from pathlib import Path
for name in ['OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS','NUMEXPR_NUM_THREADS']:
    os.environ[name]='1'
os.environ["CUDA_VISIBLE_DEVICES"]="-1"
if sys.platform=='win32':
    c.windll.kernel32.SetPriorityClass(c.c_void_p(-1),0x40)
import numpy as np
root=Path(__file__).resolve().parent
lib=c.CDLL(str(root/'cache'/('selector.dll' if sys.platform=='win32' else 'selector.so')))
I,P=c.c_int,c.c_void_p
sel=lib.select2
sel.restype=I
sel.argtypes=[I,P,P,I,I,I,c.c_uint64,P]
exp=lib.export2
exp.restype=c.c_double
exp.argtypes=[I,P,P,I,P,P,P]
def addr(a):
    assert a.dtype==np.float64 and a.flags.c_contiguous
    return a.ctypes.data
ref=lib.reference2
ref.restype=I
ref.argtypes=sel.argtypes
cdf=lib.at_cdf
cdf.restype=I
cdf.argtypes=[I,P,c.c_double]
def pick(p,q,x,y,m,seed,fn=sel):
    if p.ndim!=1 or q.shape!=p.shape or not 0<len(p)<=2**31-1:raise ValueError('invalid table shape')
    info=np.zeros(3)
    i=fn(len(p),addr(p),addr(q),x,y,m,seed,addr(info))
    if i==-1:raise ValueError("invalid proposals or label budget")
    if i==-2:raise FloatingPointError("unresolved selection: use rational.Exact for the entire table")
    if not (0<=i<len(p) and p[i]>0):raise FloatingPointError("output outside target support")
    return i,info
def exact(p,q):
    # No label constraint. Direct deficit by minimum-cost subsets in increasing ratio order.
    idx=np.flatnonzero(q>0)
    j=idx[np.argsort(p[idx]/q[idx])]
    return 1-max(0.,float(np.max(np.cumsum(q[j])**2-np.cumsum(p[j]))))
def baseline(p,q):
    r=np.maximum(0,p-q)
    return 1-np.maximum(0,r-r.sum()*q).sum()
def audit(p,q,m,small=False):
    n=len(p)
    R=np.zeros((n,m));keep=np.zeros(m);r=np.zeros(n)
    d=exp(n,addr(p),addr(q),m,addr(R),addr(keep),addr(r))
    if d<0:raise FloatingPointError("plan rejected")
    Q=q@R
    a=np.cumsum(Q)-Q
    # Group wins if first and second <= it, or second and first < it.
    u=q*(R@((2*a+Q)*keep))
    err=max(abs(u+r-p).max(),abs(u.sum()+d-1),abs(r.sum()-d),-r.min(),
            -R.min(),abs(R.sum(1)-1).max(),-keep.min(),keep.max()-1)
    opt=exact(p,q)
    if small:
        brut=max(sum(q[j] for j in range(n) if (s>>j)&1)**2-sum(p[j] for j in range(n) if (s>>j)&1) for s in range(1<<n))
        H=np.zeros(n);D=np.zeros(n)
        for i in range(n):
            for j in range(n):
                for x in np.flatnonzero(R[i]):
                    for y in np.flatnonzero(R[j]):
                        z=q[i]*q[j]*R[i,x]*R[j,y]
                        take=z*keep[max(x,y)]
                        D[i if x>=y else j]+=take
                        if d>1.e-13:H+=(z-take)*r/d
        err=max(err,abs(D-u).max(),abs(D+H-p).max(),abs(1-opt-brut))
    gap=opt-(1-d)
    assert err<1.e-10 and -1.e-10<=gap<=1/(2*m-1)**2+1.e-10,(err,gap,m)
    return err,gap
def main():
    rng=np.random.default_rng(6592)
    tests=[]
    for h in range(48):
        n=2+h%6
        p=rng.integers(0,8,n);q=rng.integers(0,8,n)
        p[0]+=1;q[-1]+=1
        if h%7==0:q=p.copy()
        for m in [2,3,5,16,32]:
            tests.append(audit(p/p.sum(),q/q.sum(),m,True))
    print('Small tables x budgets',len(tests),'largest discrepancy',max(x for x,y in tests))
    p=np.array([.06,.12,.20,.28,.34]);q=np.full(5,.2)
    counts=np.zeros(5);N=50000
    for seed in range(N):
        x,y=rng.integers(5,size=2)
        i,_=pick(p,q,x,y,3,seed)
        counts[i]+=1
    assert abs(counts/N-p).max()<.01
    print('Sample check on the fixed kernel',N,counts/N)
if __name__=='__main__':main()
