"""Exact two-draw encoder for rational weights. No model or native code required."""
from fractions import Fraction as F
from itertools import product
from random import SystemRandom

def normalized(a):
    v=list(map(F,a))
    if not v or min(v)<0 or not sum(v):raise ValueError('invalid weights')
    z=sum(v)
    return [x/z for x in v]

def event(u,rng):
    if not 0<=u<=1:raise ArithmeticError('invalid coin')
    return rng.randrange(u.denominator)<u.numerator

def categorical(v,rng):
    remaining=sum(v)
    for j,x in enumerate(v):
        if x and event(x/remaining,rng):return j
        remaining-=x
    raise ArithmeticError('empty categorical law')

class Exact:
    def __init__(self,p,q,m):
        self.p=p=normalized(p);self.q=q=normalized(q)
        if len(p)!=len(q) or m<2:raise ValueError('shape or budget')
        self.m=m
        knots=[F(4*j,2*m-1) for j in range(m)]
        Q=[F(0)]*m
        self.codes=[]
        for t,w in zip(p,q):
            z=min(F(m-1),t/w/knots[1]) if w else F(0)
            a=min(int(z),m-2)
            self.codes.append((a,z-a))
            Q[a]+=w*(1-(z-a));Q[a+1]+=w*(z-a)
        x=[F(0)];y=[F(0)]
        for j,w in enumerate(Q):
            x.append(x[-1]+w)
            y.append(y[-1]+w*knots[j])
        self.d=d=max(a*a-b for a,b in zip(x,y))
        W=[max(F(0),a*a-d) for a in x]
        self.keep=[(W[j+1]-W[j])/(x[j+1]**2-x[j]**2) if Q[j] else F(0) for j in range(m)]
        self.swaps=[]
        A=[b-a for a,b in zip(W,W[1:])]
        for j in range(m):
            for i in range(j):
                if A[j]<=Q[j]*knots[j]:break
                if A[i]>=Q[i]*knots[i]:continue
                f=min(Q[i]*knots[i]-A[i],A[j]-Q[j]*knots[j])
                w=f/(A[j]/Q[j]-A[i]/Q[i])
                assert 0<w<=min(Q[i],Q[j])
                self.swaps.append((i,j,w/Q[i],w/Q[j]))
                A[i]+=f;A[j]-=f
            assert A[j]<=Q[j]*knots[j]
        c=[a/w if w else F(0) for a,w in zip(A,Q)]
        self.r=[t-w*((1-b)*c[j]+b*c[j+1]) for t,w,(j,b) in zip(p,q,self.codes)]
        assert min(self.r)>=0 and sum(self.r)==d and sum(A)==1-d
    def mark(self,i,rng):
        a,b=self.codes[i]
        g=a+int(event(b,rng))
        for l,h,s,t in reversed(self.swaps):
            if g==l and event(s,rng):g=h
            elif g==h and event(t,rng):g=l
        return g
    def sample(self,x,y,rng=None):
        if not (0<=x<len(self.q) and 0<=y<len(self.q) and self.q[x] and self.q[y]):
            raise ValueError('impossible proposals')
        rng=rng or SystemRandom()
        a,b=self.mark(x,rng),self.mark(y,rng)
        if event(self.keep[max(a,b)],rng):return (x if a>=b else y),True
        return categorical(self.r,rng),False
    def enumerate(self):
        # Build full rows by forward matrix operations, independent of sample()'s reverse walk.
        m=self.m
        M=[[F(i==j) for j in range(m)] for i in range(m)]
        for i,j,s,t in self.swaps:
            u,v=M[i],M[j]
            M[i]=[(1-s)*a+s*b for a,b in zip(u,v)]
            M[j]=[t*a+(1-t)*b for a,b in zip(u,v)]
        atoms=[]
        for i,(j,b) in enumerate(self.codes):
            for g,(u,v) in enumerate(zip(M[j],M[j+1])):
                z=self.q[i]*((1-b)*u+b*v)
                if z:atoms.append((i,g,z))
        out=[F(0)]*len(self.p)
        decline=extra=F(0)
        for (i,g,w),(j,h,v) in product(atoms,repeat=2):
            a=w*v*self.keep[max(g,h)]
            out[i if g>=h else j]+=a
            decline+=w*v-a
            if self.d:extra+=(w*v-a)*sum(self.r[t] for t in {i,j})/self.d
        assert decline==self.d and [a+b for a,b in zip(out,self.r)]==self.p
        return 1-self.d,1-self.d+extra

def extreme():
    q=[F(1,2**600)]+[F(1,2**j) for j in range(1,601)]
    p=q.copy();p[0]=F(0);p[-1]*=2
    assert sum(q)==sum(p)==1
    return p,q
if __name__=='__main__':
    import random
    p,q=extreme()
    ref=Exact(p,q,8)
    print('Dyadic case: strictly positive deficit',ref.d>0,'forbidden residual',ref.r[0])
    assert ref.r[0]==0 and ref.d>0 and ref.keep[0]==0
    assert all(ref.sample(0,0,random.Random(i))[0]!=0 for i in range(30))
    print('Five classes, fixed three-label ratio grid:',Exact([3,6,10,14,17],[1]*5,3).enumerate())
