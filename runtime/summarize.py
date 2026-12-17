"""Recompute the comparison from small CSV results. No models or third-party imports."""
from pathlib import Path
import csv,itertools,random
from statistics import mean
base=Path(__file__).resolve().parent
def load(name):
    with (base/name).open(encoding='utf8') as f:return list(csv.DictReader(f))
def vector(rows,key):return [float(r[key]) for r in rows]
def total(rows,key):return sum(vector(rows,key))
def summary():
    x=load('paired.csv');rs=load('runs.csv')
    assert len(x)==len({(r['prompt'],r['offset']) for r in x})==128
    assert max(vector(x,'error'))<1e-10
    diff=[float(r['opt'])-float(r['m32']) for r in x]
    assert min(diff)>=-1e-10 and max(diff)<1/63**2+1e-10
    for m in ['one','rrs','m3','m8','m32','m128','opt','greedy','us0','us32']:
        print(m,format(mean(vector(x,m)),'.10f'))
    print('Worst m32 direct deficit relative to optimum',max(diff))
    print('Worst channel check',max(vector(x,'error')))
    print('Incremental microseconds per extra direct return',
          (total(x,'us32')-total(x,'us0'))/(total(x,'m32')-total(x,'rrs')))
    modes=['AR','one','rrs','labels32','greedy']
    assert len(rs)==len({(r['mode'],r['prompt'],r['rep']) for r in rs})==120
    t={}
    for m in modes:
        a=[r for r in rs if r['mode']==m]
        assert len(a)==24 and all(int(r['calls'])+int(r['hits'])==40==int(r['tokens']) for r in a)
        assert all(int(r['seed'])==37261+int(r['prompt'])+100*int(r['rep']) for r in a)
        t[m]=[total([r for r in a if int(r['prompt'])==i],'ms') for i in range(8)]
        print(m,'tokens/s %.4f'%(960000/sum(t[m])), 'milliseconds, calls, hits, attempts, direct, EOS',
            *(round(total(a,k),4) for k in ['ms','calls','hits','attempts','direct','eos']))
    # Equal prompt weight, keep all three repetitions of each prompt together.
    # There are C(15,7) possible multiplicity vectors for eight resampled prompts.
    from math import factorial,prod
    for m in ['AR','rrs','greedy']:
        ratio=sum(t[m])/sum(t['labels32'])
        wins=sum(a>b for a,b in zip(t[m],t['labels32']))
        vals=[]
        for ids in itertools.combinations_with_replacement(range(8),8):
            w=factorial(8)//prod(factorial(ids.count(j)) for j in range(8))
            vals.append((sum(t[m][j] for j in ids)/sum(t['labels32'][j] for j in ids),w))
        assert sum(z for _,z in vals)==8**8
        vals.sort()
        def quantile(level):
            u=0
            for v,w in vals:
                u+=w
                if u>=level*8**8:return v
        print('labels32 vs',m,'throughput ratio %.5f, prompt wins %d/8, bootstrap %.5f to %.5f'%
              (ratio,wins,quantile(.025),quantile(.975)))
if __name__=='__main__':summary()
