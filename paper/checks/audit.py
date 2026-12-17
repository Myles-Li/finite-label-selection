"""Reproduce all new finite checks with Python 3.10+ and no third-party packages."""
from pathlib import Path
import csv,random,sys
from fractions import Fraction as F
from itertools import product
from rank import Z,O,loss,plan,enumerate_plan,bound,deficit
from pairs import verify
if sys.platform=='win32':
    import ctypes
    ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x40)
base=Path(__file__).resolve().parent

def norm(v):return [F(t,sum(v)) for t in v]
def grid(*xs):return [Z]+[F(x,200) for x in xs]+[O]
def hard(n,k):
    p=[F(j**k-(j-1)**k,n**k) for j in range(1,n+1)]
    p[-1]+=p[0];p[0]=Z
    return p,[F(1,n)]*n
def verify_lower(rng):
    # Random independent channels, possibly different orderings, reserve one label per seed.
    comparisons=0
    for k in (2,3,4):
        for m in (2,3,4):
            for _ in range(10):
                q=norm([rng.randint(1,8) for _ in range(5)])
                R=[[O]+[Z]*(m-1)]+[norm([rng.randint(1,10) for _ in range(m)]) for _ in q[1:]]
                Q=[sum(w*r[j] for w,r in zip(q,R)) for j in range(m)]
                u=[Z]*m
                for marks in product(range(m),repeat=k):
                    x=O
                    for j in marks:x*=Q[j]
                    v=norm([rng.randint(0,6) if j else 0 for j in marks]+[1])
                    for j,z in zip(marks,v):u[j]+=x*z
                slopes=[a/b for a,b in zip(u,Q)]
                a=[w*sum(t*s for t,s in zip(row,slopes)) for w,row in zip(q,R)]
                d=1-sum(a)
                g=[Z]
                for j in sorted(range(m),key=slopes.__getitem__):g.append(g[-1]+Q[j])
                for S in range(1<<len(q)):
                    x=sum((w for i,w in enumerate(q) if S>>i&1),Z)
                    v=sum((w for i,w in enumerate(a) if S>>i&1),Z)
                    assert v+d>=x**k+loss(g,x,k)
                    comparisons+=1
    return comparisons

def main():
    verify()
    rng=random.Random(4361205)
    a=[(F(1,2),grid(28,105)),(F(1,2),grid(48,137))]
    e=bound(a,2)
    assert e[0]==e[1]<F(1,25)
    print('two-grid error:',e[0],float(e[0]))
    print('fixed encoder, k=2, m=3:',bound([(O,grid(40,120))],2))
    assert bound([(O,grid(40,120))],2)==(F(1,25),F(1,25))
    for k in [2,3]:
        for n in range(2,9):assert deficit(*hard(n,k),k)==F(1,n**k)
    rows=[];moves=events=interior=0
    for k in (2,3):
        for lottery in [[(O,grid(0,100))],[(O,grid(50,50))],[(O,grid(200,200))],a,
                        [(F(1,3),grid(0,40)),(F(2,3),grid(30,170))]]:
            for j in range(12):
                p,q=hard(4,k) if not j else (norm([rng.randint(0,6),rng.randint(1,5),rng.randint(0,5),rng.randint(0,8)]),norm([rng.randint(1,9),rng.randint(1,7),rng.randint(0,3),rng.randint(0,4)]))
                h,z,count,direct,hit=enumerate_plan(p,q,k,lottery)
                moves+=h;events+=count
                interior+=int(z not in set(x for _,g in lottery for x in g))
                D=deficit(p,q,k);assert 1-direct-D<=bound(lottery,k)[1]
                fmt=lambda t:','.join(map(str,t))
                rows.append([k,fmt(q),fmt(p),'|'.join(str(w)+'@'+fmt(g) for w,g in lottery),D,direct,hit,z,h,count])
    print('plans, events, exchanges, interior cuts:',len(rows),events,moves,interior)
    print('lower inequalities checked:',verify_lower(rng))
    with (base/'plans.csv').open('w',newline='',encoding='utf-8') as f:
        out=csv.writer(f);out.writerow('k q p lottery full_deficit direct hit cutoff swaps events'.split());out.writerows(rows)
if __name__=='__main__':main()
