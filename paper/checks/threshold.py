"""Independent fixed-lower / two-rule-upper witnesses for several proposal counts."""
from fractions import Fraction as Q
from pathlib import Path
import csv

def grow(a,k):
    l=a;r=1+16/k
    for _ in range(72):
        b=(l+r)/2
        if b==l or b==r:break
        s=(b**k-a**k)/(b-a)
        x=(s/k)**(1/(k-1))
        if a**k+(x-a)*s-x**k<1:l=b
        else:r=b
    b=(l+r)/2
    return b,((b**k-a**k)/((b-a)*k))**(1/(k-1))
def loss(a,b,x,k):
    if x<=a:return a**k-x**k
    l,r=(a,b) if x<=b else (b,Q(1))
    return ((r-x)*l**k+(x-l)*r**k)/(r-l)-x**k
def witness(k,e):
    # Floating point chooses candidate points only. The two certificates below are rational.
    b,y=grow(1.,k);c,z=grow(b,k)
    def grid(w):return Q(round(w/c*10**13),10**13)
    a,b,y,z=map(grid,(1.,b,y,z))
    assert 0<a<y<b<z<1
    # Every fixed partition either ends the flat cell at or beyond a,
    # brackets [a,b] with its middle cell, or brackets [b,1] with the last.
    lower=min(a**k,loss(a,b,y,k),loss(a,b,z,k))
    U=400 if k==2 else 338 if k<=4 else 306 if k<=6 else 295
    p=a*(1-e*Q(U-99,100*k));q=b*(1-e*Q(2,5*k))
    assert 0<p<y<q<z<1
    def f(x):return (1-e)*loss(p,q,x,k)+e*loss(y,z,x,k)
    upper=best=Q(0)
    for l,r in zip([Q(0),p,y,q,z],[p,y,q,z,Q(1)]):
        s=(f(r)+r**k-f(l)-l**k)/(r-l)
        x=l;v=r
        for _ in range(26):
            t=(x+v)/2
            if k*t**(k-1)<s:x=t
            else:v=t
        best=max(best,f(x),f(v))
        upper=max(upper,f(x)+max(0,s-k*x**(k-1))*(v-x))
    assert best<=upper
    return lower,upper,best,a,b,y,z,p,q
def main():
    rows=[]
    for k in [*range(2,13),16,24,32,64]:
        low,high,value,*points=witness(k,Q(1,1000))
        assert low>high
        rows.append([k,*map(str,points),int(low*10**13),-( (-high*10**13)//1 )])
        assert rows[-1][-2]>rows[-1][-1]
    # A finite step is not a universal inequality. At 1/200 the first error alone exceeds 1/25.
    _,_,_,a,b,y,z,p,q=witness(2,Q(1,200))
    assert (199*p*p+y*y)/200>Q(1,25)
    with Path(__file__).with_name('threshold.csv').open('w',encoding='utf8',newline='') as f:
        w=csv.writer(f);w.writerow('k a b y z p q lower_floor_1e13 upper_ceil_1e13'.split());w.writerows(rows)
    print('Strict rational witnesses:',len(rows),'cases. Larger-step failure at k=2 confirmed.')
if __name__=='__main__':main()
