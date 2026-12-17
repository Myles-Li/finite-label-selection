"""Independent checks of the two-grid example, the score proof, and fixed-rule limits.
No dependence on rank.py or manuscript libraries."""
from fractions import Fraction as F
from itertools import product
import sys,random
if sys.platform=='win32':
    import ctypes
    ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x40)
def rational_grid():
    # Derive the averaged line from its slopes and intercepts in each cell.
    u=F(1,200)
    a,b,c,d=[t*u for t in (28,48,105,137)]
    parts=[[(0,a*a),(a+c,-a*c),(1+c,-c)],[(0,b*b),(b+d,-b*d),(1+d,-d)]]
    cuts=[0,a,b,c,d,1]
    results=[]
    for j,(i,t) in enumerate([(0,0),(1,0),(1,1),(2,1),(2,2)]):
        m=(parts[0][i][0]+parts[1][t][0])*F(1,2)
        v=(parts[0][i][1]+parts[1][t][1])*F(1,2)
        y=min(max(m/2,cuts[j]),cuts[j+1])
        results.append(m*y+v-y*y)
    assert max(results)==F(6249,160000)
    print('Averaged chord maxima:',*[str(x) for x in results])
    assert results==list(map(F,['0.0386','0.0196890625','0.03905625','0.03045625','0.03900625']))

def payoff(q,v,R,k):
    probabilities=[sum(t*x for t,x in zip(q,col)) for col in zip(*R)]
    posterior=[sum(t*x*a for t,x,a in zip(q,col,v))/p if p else F(0) for col,p in zip(zip(*R),probabilities)]
    reward=F(0)
    for tags in product(range(len(probabilities)),repeat=k):
        w=F(1)
        for j in tags:w*=probabilities[j]
        reward+=w*max(F(0),*(posterior[i] for i in tags))
    return reward,[probabilities[j] for j in sorted(range(len(probabilities)),key=posterior.__getitem__)]
def scores():
    rng=random.Random(71139);cases=0
    def simplex(n):
        x=[rng.randrange(1,9) for _ in range(n)]
        return [F(t,sum(x)) for t in x]
    for k,m in product((2,3,4),(2,3,4)):
        for _ in range(25):
            q=simplex(5);v=sorted(F(rng.randint(-3,7),7) for _ in q)
            v[0]=F(-1);v[-1]=F(1)
            plus=[max(x,F(0)) for x in v]
            R=[simplex(m) for _ in q]
            ref,width=payoff(q,plus,R,k)
            ys=[sum(width[:j],F(0)) for j in range(m+1)]
            xs=[sum(q[:i],F(0)) for i in range(len(q)+1)]
            S=[[max(F(0),min(xs[i+1],b)-max(xs[i],a))/w for a,b in zip(ys,ys[1:])] for i,w in enumerate(q)]
            best=payoff(q,plus,S,k)[0]
            full=sum((b**k-a**k)*s for a,b,s in zip(xs,xs[1:],plus))
            gap=F(0)
            for i,t in enumerate(xs[1:-1]):
                a,b=next((a,b) for a,b in zip(ys,ys[1:]) if a<=t<=b)
                gap+=(plus[i+1]-plus[i])*((a**k*(b-t)+b**k*(t-a))/(b-a)-t**k)
            assert full-best==gap and best>=ref
            T=[[1]+[0]*m if u<=0 else [0]+row for u,row in zip(v,S)]
            assert payoff(q,v,T,k)[0]>=best
            cases+=1
    print('Independent score and signed isolation identities:',cases)
def primal(k,m):
    # Proof uses primal F=x^k (not the earlier conjugate experiment).
    def gap(l,r):
        if r<=l:return 0.
        slope=(r**k-l**k)/(r-l)
        x=(slope/k)**(1/(k-1))
        return l**k+slope*(x-l)-x**k
    x=0.;y=1.
    for _ in range(52):
        e=(x+y)/2
        a=e**(1/k)
        for _ in range(m-1):
            if gap(a,1)<=e:a=1;break
            l=a;r=1.
            for _ in range(46):
                u=(l+r)/2
                if gap(a,u)<=e:l=u
                else:r=u
            a=l
        if a==1:y=e
        else:x=e
    return y
if __name__=='__main__':
    rational_grid()
    scores()
    expected={2:[1/(2*m-1)**2 for m in (2,3,5,17)],3:[0.13496996539,0.050465550413,0.015967375173,0.0012143293138],
              4:[0.1456196702,0.05535657075,0.017712009138,0.0013608728293]}
    for k,vs in expected.items():
        z=[primal(k,m) for m in (2,3,5,17)]
        assert max(abs(a-b) for a,b in zip(vs,z))<1e-10
        print(f'primal k={k}:',*[round(x,12) for x in z])
