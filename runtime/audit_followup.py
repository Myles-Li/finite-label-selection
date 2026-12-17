"""Validate the archived follow-up and compute prompt-block uncertainty. Standard library."""
from pathlib import Path
import csv,itertools,math,statistics,sys
root=Path(__file__).resolve().parent
def read(name):
    with (root/name).open(encoding='utf8',newline='') as f:return list(csv.DictReader(f))
def v(r,key):return [float(i[key]) for i in r]
def mean(r,key):return statistics.mean(v(r,key))
def ratio(a,b):
    q=[]
    for c in itertools.combinations_with_replacement(range(8),8):
        w=math.factorial(8)//math.prod(math.factorial(c.count(i)) for i in range(8))
        q.append((sum(a[i] for i in c)/sum(b[i] for i in c),w))
    q.sort()
    def quant(r):
        u=0
        for t,w in q:
            u+=w
            if u>=8**8*r:return t
    return tuple(round(z,6) for z in (sum(a)/sum(b),quant(.025),quant(.975)))
def by_prompt(rows,k):
    return [sum(v([r for r in rows if r['prompt']==str(i)],k)) for i in range(8)]
def main():
    old=read('paired.csv');z=read('matched.csv')
    methods=['rrs','ref8','new8','ref32','new32']
    rows={k:[] for k in methods}
    assert len(z)==5120
    for j in range(1024):
        group=z[5*j:5*j+5]
        assert {r['method'] for r in group}==set(methods)
        assert [int(r['order']) for r in group]==list(range(5))
        prev=old[j//8]
        for r in group:
            k=r['method']
            rows[k].append(r)
            assert r['prompt']==prev['prompt'] and r['offset']==prev['offset'] and int(r['rep'])==1+j%8
            expect='rrs' if k=='rrs' else 'm'+k[3:]
            assert abs(float(r['direct_rate'])-float(prev[expect]))<2e-10
        for a,b in [('ref8','new8'),('ref32','new32')]:
            assert all(rows[a][-1][key]==rows[b][-1][key] for key in ['hit','direct','duplicate','direct_rate'])
    for m in methods:
        a=rows[m];t=v(a,'us')
        print(m,len(a),'mean, median, p95 (us), direct p, hits',
              *(round(x,8) for x in (statistics.mean(t),statistics.median(t),sorted(t)[972],mean(a,'direct_rate'),int(sum(v(a,'hit'))))))
    for a,b in [('new8','ref8'),('new32','ref32'),('new8','new32')]:
        print('Latency ratio',a,'/',b,ratio(by_prompt(rows[a],'us'),by_prompt(rows[b],'us')))
    for k in ('new8','new32'):
        breakeven=(mean(rows[k],'us')-mean(rows['rrs'],'us'))/(mean(rows[k],'direct_rate')-mean(rows['rrs'],'direct_rate'))
        print(k,'incremental us per extra direct return vs rrs',round(breakeven,3))
    profile=read('profiles.csv')
    assert len(profile)==128
    for r,o in zip(profile,old):
        assert all(r[k]==o[k] for k in ['prompt','offset'])
        assert abs(float(r['opt'])-float(o['opt']))<2.e-10
        assert abs(float(r['grid3'])-float(o['m3']))<2.e-10
        for key,limit in [('fixed',.04),('two',.03905625),('continuous',.037635103945),('fivebit',.037648893)]:
            assert -1.e-10<=float(r['opt'])-float(r[key])<=limit+1.e-10
    def wins(k):
        d=[float(r[k])-float(r['fixed']) for r in profile]
        return [sum(y>1.e-10 for y in d),sum(y< -1.e-10 for y in d)]
    print('Rank profiles, mean direct and higher/lower vs fixed')
    for k in ('fixed','two','fivebit','continuous','grid3'):
        print(k,round(mean(profile,k),9),wins(k))
    losses=[float(r['fixed'])-float(r['continuous']) for r in profile]
    worst=profile[losses.index(max(losses))]
    print('Largest loss, zero-based prompt and offset',max(losses),worst['prompt'],worst['offset'])
    y=read('followup.csv');base=read('runs.csv')
    assert len(y)==120 and len(base)==120
    def tag(r):return r['prompt'],r['rep'],r['mode']
    lookup={tag(r):r for r in y}
    assert len(lookup)==120
    copied=[r for r in base if tag(r) in lookup]
    assert len(copied)==96
    changed=[r for r in copied if any(r[k]!=lookup[tag(r)][k] for k in ('digest','calls','attempts','hits','direct','tokens','eos'))]
    print('Shared run records checked, differences',len(copied),len(changed))
    assert not changed
    totals={}
    for k in ['AR','rrs','labels8','labels32','greedy']:
        a=[r for r in y if r['mode']==k]
        assert len(a)==24 and all(int(r['calls'])+int(r['hits'])==int(r['tokens'])==40 for r in a)
        totals[k]=by_prompt(a,'ms')
        print(k,'tokens/s, calls, hits, attempts',round(960000/sum(totals[k]),4),
              *(int(sum(v(a,t))) for t in ('calls','hits','attempts')))
    for k in ['labels8','labels32']:
        for m in ['AR','rrs','greedy','labels32']:
            if k!=m:print('Throughput ratio',k,'/',m,ratio(totals[m],totals[k]))
    # When the paper is available, compare all numerical entries in Tables 4 to 6.
    files=[root.parent/'paper'/'paper.typ',root.parents[1]/'\u8bba\u6587'/'english'/'paper.typ']
    paper=next((path for path in files if path.exists()),None)
    if paper and "--fresh" not in sys.argv:
        src=paper.read_text('utf8')
        def check(fields):
            token=','.join('['+str(v)+']' for v in fields)
            assert token in src,token
        for key,name in zip(methods,['Sequential rejection','8 labels, reference','8 labels, revised',
                                     '32 labels, reference','32 labels, revised']):
            a=rows[key]
            check([name,f"{100*mean(a,'direct_rate'):.4f}%",f"{mean(a,'us'):.2f}",f"{statistics.median(v(a,'us')):.2f}"])
        for key,name in zip(['AR','rrs','labels8','labels32','greedy'],
                             ['Target only','Sequential rejection','8 labels, revised','32 labels, revised','Greedy, changed law']):
            sub=[r for r in y if r['mode']==key]
            check([name,int(sum(v(sub,'calls'))),int(sum(v(sub,'hits'))) if key!='AR' else '—',f"{960000/sum(totals[key]):.2f}"])
        for key,name in zip(['fixed','two','fivebit','continuous','grid3'],['Fixed rank partition',
                          'Two partitions from Table 2','32 equal weights','Continuous optimum','Fixed ratio grid of E.1']):
            check([name,f'{100*mean(profile,key):.4f}%',*(wins(key) if key!='fixed' else ['—','—'])])
        print('PASS. Every cell in Tables 4 to 6 agrees with the CSV files.')
if __name__=='__main__':main()
