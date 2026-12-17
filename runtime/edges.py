"""Numerical regressions against rational enumeration, including the original failure."""
from verify import np,pick,ref,addr,cdf,audit,baseline,exact
from rational import Exact,extreme
from fractions import Fraction as F
from itertools import product
import random,math
def test():
    p,q=extreme()
    assert sum(p)==sum(q)==1 and q[0]**2==F(1,2**1200)
    assert float(q[0])>0 and float(q[0])**2==0
    u,v=map(lambda t:np.asarray(t,dtype='float64'),(p,q))
    for fn in (ref,None):
        try:pick(u,v,0,0,8,0,*([fn] if fn else []))
        except FloatingPointError:pass
        else:raise AssertionError('underflow did not stop')
    a=Exact(p,q,8)
    assert a.keep[0]==a.r[0]==0 and a.d>0
    assert all(a.sample(0,0,random.Random(j))[0]!=0 for j in range(50))
    print('Dyadic regression: fast and reference plans stopped. Exact output avoids token 0.')
    q=np.array([1.,np.nextafter(0.,1.)])
    assert pick(q,q,1,1,0,2)[0]==1
    b=np.array([0.,.25,0.,.75,0.])
    for z,expect in [(0.,1),(np.nextafter(.25,0.),1),(.25,3),(np.nextafter(1.,0.),3)]:
        assert cdf(len(b),addr(b),z)==expect
    try:pick(b,b,0,1,3,15)
    except ValueError:pass
    else:raise AssertionError('impossible proposal')
    print('CDF endpoints, zero masses, invalid proposals and subnormal identical-law rejection passed.')
    hist=[v for v in product(range(4),repeat=3) if sum(v)==3]
    total=zero=dup=extra=diff=0;worst=0
    for pv,qv in product(hist,repeat=2):
        p=np.array(pv)/3;q=np.array(qv)/3
        for m in (2,3,8,32):
            a=Exact(pv,qv,m)
            d,h=a.enumerate()
            assert d<=h and float(h)<=exact(p,q)+1.e-12
            zero+=d==1;extra+=h>d
            err,gap=audit(p,q,m,True);worst=max(worst,err)
            for i,j in product(np.flatnonzero(q),repeat=2):
                for seed in (3,8):
                    output,info=pick(p,q,i,j,m,seed)
                    other,check=pick(p,q,i,j,m,seed,ref)
                    assert output==other and np.array_equal(info,check)
                    assert p[output]>0 and abs(info[0]-float(d))<1.e-12
                    t,direct=a.sample(i,j,random.Random(seed))
                    assert p[t]>0 and (not direct or t in (i,j))
                    dup+=int(i==j);diff+=1
            total+=1
    print('Exact grids, unit direct, extra hit, draws, duplicate draws:',total,zero,extra,diff,dup)
    print('Largest channel discrepancy',worst)
    # Adjacent representable inputs on either side of each internal threshold.
    count=0
    for m in (3,8,32):
        for j in range(1,m):
            q=np.array([.25,.75])
            pivot=j/(2*m-1)
            for z in [np.nextafter(pivot,0.),pivot,np.nextafter(pivot,1.)]:
                p=np.array([z,1-z])
                d,_=Exact(p,q,m).enumerate()
                got=pick(p,q,1,1,m,9)[1][0]
                assert abs(got-float(d))<2.e-13
                audit(p,q,m,True)
                count+=1
    print('Knot-neighbor tests',count)
if __name__=='__main__':test()
