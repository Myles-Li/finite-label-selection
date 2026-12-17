"""New theorem on the stored experimental design. Probability calculations only, no selector timing."""
from bench import Neo,prompts,sample,law,encode
from verify import root,np
import random,csv
from fractions import Fraction as F
def compute(p,q):
    ids=np.flatnonzero(q>0)
    idx=ids[np.argsort(p[ids]/q[ids],kind='stable')]
    x=np.r_[0.,q[idx].cumsum()];y=np.r_[0.,p[idx].cumsum()]
    def profile(a,b):
        return a*a+(a+b)*np.maximum(x-a,0)+(1-a)*np.maximum(x-b,0)
    def direct(v):
        return 1-max(0.,(v-y).max())
    r=3/(2+4*np.sqrt(3.));l=.25+5*r/12;h=.75+r/6
    # Integrate each positive part on its support, independently of the flat-loss formula.
    u=np.minimum(x,r)
    integral=l*x*u+((1+1/(2*r))*x-l)*u**2/2-((1+1/(2*r))+x/(4*r))*u**3/3+u**4/(16*r)
    v=1-np.sqrt(np.maximum(0,1-4*r*(np.clip(x,l,h)-l)))
    integral+=(x-l)*(v-v**2/2)-(v**2-v**3+v**4/4)/(4*r)
    mean=r*r/3+integral/r
    assert np.max(mean-x*x)<=r*r/3+1e-12
    # Evaluate the rational public scheme using merged slope changes in O(|V| log s).
    a=(2*np.arange(32)+1)*(.336/64)
    b=.39+(2*a-a*a)/(4*.336)
    knots=np.r_[a,b];w=np.r_[a+b,1-a]/32
    cuts=np.searchsorted(knots,x)
    finite=np.mean(a*a)+np.r_[0.,w.cumsum()][cuts]*x-np.r_[0.,(w*knots).cumsum()][cuts]
    assert np.max(finite-x*x)<.037649
    return dict(opt=direct(x*x),fixed=direct(profile(.2,.6)),
                two=direct((profile(.14,.525)+profile(.24,.685))/2),
                fivebit=direct(finite),continuous=direct(mean))
def main():
    L,S=Neo(8),Neo(1)
    rng=random.Random(71951)
    with (root/'paired.csv').open(encoding='utf8') as f:old=list(csv.DictReader(f))
    out=[]
    for i,t in enumerate(prompts):
        ids=encode(t);L.end=S.end=0
        for j in range(16):
            p=law(L.step(ids[L.end:])[0]);q=law(S.step(ids[S.end:])[0])
            ids.append(sample(p,rng))
            d=compute(p,q)
            row=old[16*i+j]
            assert abs(d['opt']-float(row['opt']))<2e-10
            out.append(dict(prompt=i,offset=j,grid3=row['m3'],**d))
            for _ in range(9):
                rng.getrandbits(64);rng.getrandbits(64);rng.getrandbits(64)
                rng.shuffle([0,32])
    with (root/'profiles.csv').open('w',newline='',encoding='utf8') as f:
        w=csv.DictWriter(f,fieldnames=out[0]);w.writeheader();w.writerows(out)
    for k in ('fixed','two','fivebit','continuous','grid3','opt'):
        x=np.array([float(row[k]) for row in out])
        d=x-[row['fixed'] for row in out]
        print(k,'mean direct, wins/losses vs fixed',x.mean(),np.sum(d>1.e-10),np.sum(d< -1.e-10))
if __name__=='__main__':main()
