"""Use the five-bit distribution in the actual rank constructor. Standard library only."""
from fractions import Fraction as F
from pathlib import Path
import random,re
from rank import plan,enumerate_plan,bound,deficit

def rules():
    a=F(42,125)
    for i in range(32):
        x=F(2*i+1,64)*a
        y=F(1,4)+5*a/12+(2*x-x*x)/(4*a)
        yield F(1,32),[F(0),x,y,F(1)]
def draw(v,rng):
    total=sum(v)
    for j,p in enumerate(v):
        if p:
            r=p/total
            if rng.randrange(r.denominator)<r.numerator:return j
            total-=p
    raise ArithmeticError('empty sampler')
def sample(built,x,y,rng):
    """Use only on two independent q draws. Return a token and a direct indicator."""
    actions,remainder,*_=built
    _,R,c=actions[rng.getrandbits(5)]
    a,b=draw(R[x],rng),draw(R[y],rng)
    take=c[max(a,b)]
    if rng.randrange(take.denominator)<take.numerator:return (x if a>=b else y),True
    return draw(remainder,rng),False
def main():
    lot=list(rules())
    src=(Path(__file__).resolve().parents[1]/'FiniteLabels.lean').read_text('utf8')
    encoded=re.findall(r'\((\d+),(\d+)\)',src.split('def rules32 : Cells := [')[1].split(']')[0])
    assert [(F(a)/1024000,F(b)/1024000) for a,b in encoded]==[(g[1],g[2]) for _,g in lot]
    upper=F(31582180157,838860800000)
    assert bound(lot,2)==(upper,upper)
    assert F(1263287206280,32*1024000**2)==upper
    assert F(4025,107136)==F(121971270028608000,611592483645*2304**2)
    rng=random.Random(99)
    checks=paths=0
    for x,y in [([0,1,1],[1,2,1]),([3,6,10,14,17],[1]*5),([2,1,0,9],[0,2,10,4]),
                ([1,1],[1,1]),([0,1],[1,0]),([1,0],[1,0]),([0,3,5,7,10],[1]*5)]:
        p=[F(i,sum(x)) for i in x];q=[F(i,sum(y)) for i in y]
        _,_,ev,d,h=enumerate_plan(p,q,2,lot)
        assert 1-deficit(p,q,2)-d<=upper and d<=h
        built=plan(p,q,2,lot)
        for j in range(20):
            u,v=draw(q,rng),draw(q,rng)
            z,keep=sample(built,u,v,rng)
            assert p[z] and (not keep or z in {u,v})
        checks+=1;paths+=ev
    print('Public 32-rule rank implementation: tables, paths',checks,paths)
if __name__=='__main__':main()
