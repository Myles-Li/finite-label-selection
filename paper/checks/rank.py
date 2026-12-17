"""Construct a verifier for a fixed partition or public lottery, using exact rational arithmetic."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from math import prod
Z=F(0); O=F(1)

def loss(g,t,k):
    """g contains 0, end of the reject cell, remaining boundaries and 1."""
    if t<=g[1]:return g[1]**k-t**k
    a,b=next((a,b) for a,b in zip(g[1:],g[2:]) if a<t<=b)
    return ((b-t)*a**k+(t-a)*b**k)/(b-a)-t**k

def bound(lottery,k):
    """Enclose the worst vertical error on each common cell. Exact when k=2."""
    ends=sorted(set(t for _,g in lottery for t in g))
    f=lambda x:sum(w*loss(g,x,k) for w,g in lottery)
    lo=hi=Z
    for a,b in zip(ends,ends[1:]):
        slope=(f(b)+b**k-f(a)-a**k)/(b-a)
        if k==2:l=r=min(b,max(a,slope/2))
        elif k*a**(k-1)>=slope:l=r=a
        elif k*b**(k-1)<=slope:l=r=b
        else:
            l,r=a,b
            for _ in range(40):
                t=(l+r)/2
                if k*t**(k-1)<slope:l=t
                else:r=t
        lo=max(lo,f(l),f(r))
        hi=max(hi,f(l)+(r-l)*max(Z,slope-k*l**(k-1)))
    return lo,hi

def deficit(p,q,k):
    # For this small independent test use every subset. Large instances can use sorted prefixes.
    return max(sum(x for j,x in enumerate(q) if i>>j&1)**k-
               sum(x for j,x in enumerate(p) if i>>j&1) for i in range(1<<len(p)))

def plan(p,q,k,lottery):
    assert sum(p)==sum(q)==sum(w for w,g in lottery)==1
    assert min(p+q)>=0 and k>=2
    assert len(set(len(g) for w,g in lottery))==1
    assert all(w>0 and g[0]==0 and g[-1]==1 and g==sorted(g) for w,g in lottery)
    m=len(lottery[0][1])-1
    ends=sorted({x for w,g in lottery for x in g})
    def G(x):
        return sum(w*(loss(g,x,k)+x**k-g[1]**k) for w,g in lottery)
    # Optimize the guaranteed direct mass on this table for the given upper profile.
    order=sorted([i for i,t in enumerate(q) if t],key=lambda i:p[i]/q[i])
    Q=P=cut=Z
    for i in order:
        Q+=q[i];P+=p[i]
        cut=max(cut,G(Q)-P)
    target=G(O)-cut
    worst=max(sum(w*loss(g,x,k) for w,g in lottery)+x**k-y for x,y in
              ((sum((a for j,a in enumerate(q) if s>>j&1),Z),
                sum((a for j,a in enumerate(p) if s>>j&1),Z)) for s in range(1<<len(p))))
    assert 1-target==worst
    assert cut>=0
    if target==0:z=O
    elif cut==0:z=Z
    else:
        l,r=next((l,r) for l,r in zip(ends,ends[1:]) if G(l)<cut<=G(r))
        z=l+(cut-G(l))*(r-l)/(G(r)-G(l))
    # Coupling rows are probability masses on a common rank refinement
    ids=sorted([i for i,v in enumerate(q) if v],key=lambda i:p[i]/q[i])
    prefixes=[Z]
    for i in ids:prefixes.append(prefixes[-1]+q[i])
    ends=sorted(set(ends+[z]+prefixes))
    cells=list(zip(ends,ends[1:]))
    value=[(G(r)-G(l))/(r-l) if l>=z else Z for l,r in cells]
    assert value==sorted(value)
    A=[[Z]*len(cells) for i in p]
    for j,i in enumerate(ids):
        for t,(l,r) in enumerate(cells):
            if l>=prefixes[j] and r<=prefixes[j+1]:A[i][t]=r-l
    mass=lambda i:sum(v*s for v,s in zip(A[i],value))
    a=[mass(i) for i in range(len(p))]
    moves=0
    for j,i in enumerate(ids):
        if a[i]<=p[i]:continue
        for b in ids[:j]:
            if a[b]>=p[b]:continue
            gap=min(a[i]-p[i],p[b]-a[b])
            x=gap/(a[i]/q[i]-a[b]/q[b])
            assert 0<x<=min(q[i],q[b])
            u,v=x/q[i],x/q[b]
            A[i],A[b]=([(1-u)*y+v*t for y,t in zip(A[i],A[b])],
                       [(1-v)*t+u*y for y,t in zip(A[i],A[b])])
            a[i]-=gap;a[b]+=gap;moves+=1
            if a[i]==p[i]:break
        assert a[i]==p[i]
    assert [sum(row) for row in A]==q and [mass(i) for i in range(len(p))]==a
    assert [sum(col) for col in zip(*A)]==[r-l for l,r in cells]
    assert sum(a)==target and all(x<=y for x,y in zip(a,p))
    response=[]
    for w,g in lottery:
        labels=[[Z]*m for _ in p];accept=[Z]*m
        for j in range(1,m):
            l,r=g[j:j+2];b=max(l,z)
            if b<r:
                accept[j]=(r**k-l**k)*(r-b)/((r-l)*(r**k-b**k))
                assert 0<accept[j]<=1
        for i in ids:
            for t,(l,r) in enumerate(cells):
                j=0 if l<z else next(j for j in range(m) if g[j]<=l<g[j+1])
                labels[i][j]+=A[i][t]/q[i]
            assert sum(labels[i])==1
        response.append((w,labels,accept))
    residual=[(x-y)/(1-target) if target<1 else Z for x,y in zip(p,a)]
    return response,residual,target,moves,z

def enumerate_plan(p,q,k,lottery):
    # Independently sum the true candidate/label events; do not use rank integrals here.
    response,residual,target,moves,z=plan(p,q,k,lottery)
    kept=hit=Z;out=[Z]*len(p);events=0
    for w,R,c in response:
        atoms=[(i,j,q[i]*r) for i,row in enumerate(R) for j,r in enumerate(row) if q[i]*r]
        for seq in product(atoms,repeat=k):
            events+=1
            weight=w*prod(x[2] for x in seq)
            i,j,_=max(seq,key=lambda x:x[1])
            take=weight*c[j]
            kept+=take;hit+=take;out[i]+=take
            rest=weight-take
            if rest:
                hit+=rest*sum(residual[u] for u in {x[0] for x in seq})
                for u,v in enumerate(residual):out[u]+=rest*v
    assert kept==target and out==p and target<=hit<=1-deficit(p,q,k)
    return moves,z,events,kept,hit
