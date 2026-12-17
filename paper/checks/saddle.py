"""Rational certificates for the three-label game. Standard library only.
The upper and lower certificates need no numerical integration or optimizer.
"""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import csv
ZERO,ONE=Q(0),Q(1)

def mass_point(t,a,l):
    return l+(2*t-t*t)/(4*a)

def certificate(n):
    # Rational approximant is a design choice, not an assumption on the true optimum.
    root3=Q(isqrt(3*10**32),10**16)
    a=3/(2+4*root3)
    l=Q(1,4)+5*a/12
    h=Q(3,4)+a/6
    assert 0<a<l<h<1
    step=a/n
    t=[j*step for j in range(n+1)]
    b=[mass_point(v,a,l) for v in t]
    assert b[0]==l and b[-1]==h
    # Slopes of a convex polygon. J(b_i) = 2*t_i by construction.
    weight=[]
    previous=ZERO
    for i in range(n):
        s=2*step/(b[i+1]-b[i])
        weight.append(s-previous)
        previous=s
    weight.append((4*a-sum((1-x)*w for x,w in zip(b,weight)))/(1-h))
    assert min(weight)>0
    M=1+sum(weight)
    D=sum((1-x)*w for x,w in zip(b,weight))
    K=sum((1-x)*(x-l)*w for x,w in zip(b,weight))
    assert D==4*a
    slope=intercept=ZERO
    for i,x in enumerate(b):
        J=slope*x-intercept
        assert J==2*t[i] and D*(x-l)==2*t[i]-t[i]**2
        slope+=weight[i]
        intercept+=weight[i]*x
    lo=K/M
    # Average of n fixed profiles. On a common interval, the mean loss
    # is linear minus x^2. Update its slope by the two hinge jumps.
    jumps=[]
    start=ZERO
    for i in range(n):
        u=step*Q(2*i+1,2)
        v=mass_point(u,a,l)
        start+=u*u/n
        jumps.extend([(u,(u+v)/n),(v,(1-u)/n)])
    prev=slope=ZERO
    intercept=hi=start
    for x,jump in sorted(jumps)+[(ONE,ZERO)]:
        y=max(prev,min(x,slope/2))
        hi=max(hi,intercept+slope*y-y*y)
        slope+=jump
        intercept-=x*jump
        prev=x
    assert slope+intercept==1 and lo<hi
    return lo,hi

def main():
    rows=[]
    for n in (2,8,32,128,512,2048):
        l,h=certificate(n)
        scale=10**14
        lo=int(l*scale)
        hi=-int((-h*scale)//1)
        assert Q(lo,scale)<=l<h<=Q(hi,scale)
        rows.append([n,f'{lo//scale}.{lo%scale:014d}',f'{hi//scale}.{hi%scale:014d}'])
    assert Q(rows[-1][1])>Q('0.03763510') and Q(rows[-1][2])<Q('0.03763511')
    with Path(__file__).with_name('saddle.csv').open('w',encoding='utf8',newline='') as f:
        w=csv.writer(f);w.writerow(['intervals','lower_outward','upper_outward']);w.writerows(rows)
    print('Rational three-label brackets:',rows)
if __name__=='__main__':main()
