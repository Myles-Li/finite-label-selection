"""CPU-only audit of the archived GPU results. No driver or model dependency."""
from pathlib import Path
import statistics as st,csv,math,sys
from audit_followup import ratio,by_prompt
root=Path(__file__).resolve().parent
def load(name):
    with (root/name).open(encoding='utf8',newline='') as f:return list(csv.DictReader(f))
def col(rows,name):return [float(t[name]) for t in rows]
def analyze(pref):
    rows=load(pref+'_paired.csv')
    methods=['rrs','labels8','labels32','labels128']
    assert len(rows)==4096
    keys=set()
    for r in rows:
        k=(r['prompt'],r['offset'],r['rep'],r['method'])
        assert k not in keys and k[-1] in methods
        keys.add(k)
        assert int(k[0]) in range(8) and int(k[1]) in range(16) and int(k[2]) in range(1,9)
        assert 0<=int(r['direct'])<=int(r['hit'])<=1 and 0<float(r['us'])<math.inf
        assert 0<=float(r['direct_rate'])<=1 and 0<=float(r['opt'])<=1
        assert 0<=float(r['error'])<=1.e-10
        gap=float(r['opt'])-float(r['direct_rate'])
        assert -1.e-10<=gap<=1
        if k[-1]!='rrs':assert gap<=1/(2*int(k[-1][6:])-1)**2+1.e-10
    for j in range(0,len(rows),4):
        sub=rows[j:j+4]
        assert set(r['method'] for r in sub)==set(methods)
        for key in ['prompt','offset','rep','opt','duplicate']:
            assert len(set(r[key] for r in sub))==1
    print(pref,'mean unrestricted',round(st.mean(col(rows,'opt')),9))
    meanD={};meanT={}
    for m in methods:
        sub=[r for r in rows if r['method']==m]
        assert len(sub)==1024
        us=col(sub,'us')
        meanD[m]=st.mean(col(sub,'direct_rate'));meanT[m]=st.mean(us)
        print(m,'mean direct, mean/median/p95 us, maximum discrepancy',round(meanD[m],9),
              *[round(a,3) for a in (meanT[m],st.median(us),sorted(us)[972])],max(col(sub,'error')) if m!='rrs' else 'unmeasured')
        if m!='rrs':
            gain=meanD[m]-meanD['rrs']
            print(m,'microseconds per additional direct return',round((meanT[m]-meanT['rrs'])/gain,4))
    runs=load(pref+'_runs.csv')
    allm=['AR','one','rrs','labels8','labels32','labels128','greedy']
    assert len(runs)==168 and len({(r['rep'],r['prompt'],r['mode']) for r in runs})==168
    totals={};rate={}
    for j in range(0,len(runs),7):
        block=runs[j:j+7]
        assert {r['mode'] for r in block}==set(allm)
        assert len({r['seed'] for r in block})==1
        assert [int(r['rank']) for r in block]==list(range(7))
    for m in allm:
        a=[r for r in runs if r['mode']==m]
        assert len(a)==24
        for r in a:
            assert int(r['calls'])+int(r['hits'])==int(r['tokens'])==40
            assert int(r['seed'])==37261+int(r['prompt'])+int(r['rep'])*100
            assert 0<=int(r['direct'])<=int(r['hits'])<=int(r['attempts'])<=int(r['calls'])
        totals[m]=by_prompt(a,'ms')
        rate[m]=960000/sum(totals[m])
        print(m,'tokens/s, p95 ms per completion, calls, hits, attempts',round(rate[m],3),
              round(sorted(col(a,'ms'))[22],3),*[int(sum(col(a,k))) for k in ['calls','hits','attempts']])
    for m in ('labels8','labels32','labels128'):
        for b in ('AR','rrs','greedy'):
            print(m,'vs',b,'ratio and central bootstrap range',ratio(totals[b],totals[m]))
    paths={(r['rep'],r['prompt'],r['mode']):r for r in runs}
    diag=load(pref+'_replay.csv')
    names=['AR','labels8','replay8','labels32','replay32']
    assert len(diag)==120 and len({(r['rep'],r['prompt'],r['mode']) for r in diag})==120
    for j in range(0,120,5):
        block=diag[j:j+5]
        assert {r['mode'] for r in block}==set(names)
        assert len({r['seed'] for r in block})==1 and [int(r['rank']) for r in block]==list(range(5))
    for r in diag:
        mode=r['mode']
        base=paths[r['rep'],r['prompt'],mode.replace('replay','labels')]
        assert all(r[k]==base[k] for k in ('seed','calls','attempts','hits','eos','tokens','digest'))
        assert r['direct']==('' if mode.startswith('replay') else base['direct'])
    print('PASS. All 120 path digests and counters agree, including 48 lookups.')
    diagT={m:by_prompt([r for r in diag if r['mode']==m],'ms') for m in names}
    diagRate={m:960000/sum(diagT[m]) for m in names}
    for m in names:
        print('ablation',m,'tokens/s',round(diagRate[m],3),'ratio to target',ratio(diagT['AR'],diagT[m]))
        if m.startswith('replay'):
            base=m.replace('replay','labels')
            print('ablation gain over real labeling',ratio(diagT[base],diagT[m]))
            T,R,A=(sum(diagT[k]) for k in (base,m,'AR'))
            print('seconds from real to target, real to lookup, fraction needed',round((T-A)/1000,4),round((T-R)/1000,4),round((T-A)/(T-R),6) if T!=R else 'undefined')
    counts={m:tuple(int(sum(col([r for r in runs if r['mode']==m],k))) for k in ['calls','hits']) for m in allm}
    meanD['opt']=st.mean(col(rows,'opt'))
    return meanD,meanT,rate,diagRate,counts
def tables(a,b):
    def record(*values):
        return ','.join('['+str(z)+']' for z in values)
    tab7=[]
    for k,name in zip(('rrs','labels8','labels32','labels128','opt'),
                      ('Sequential rejection','8 labels','32 labels','128 labels','Full optimum')):
        row=[name]
        for x in [a,b]:
            row.extend([f'{100*x[0][k]:.4f}%',f'{x[1][k]:.2f}' if k!='opt' else '—'])
        tab7.append(record(*row))
    tab8=[]
    for k,name in zip(('AR','one','rrs','labels8','labels32','labels128','greedy'),
                      ('Target only','One proposal','Sequential rejection','8 labels','32 labels','128 labels','Greedy, changed law')):
        row=[name]
        for x in [a,b]:
            row.extend([x[4][k][0],f'{x[2][k]:.2f}'])
        tab8.append(record(*row))
    tab9=[]
    for x,tag in [(a,'8M'),(b,'28M')]:
        tab9.append(record(tag,*[f'{x[3][k]:.2f}' for k in ('AR','labels8','replay8','labels32','replay32')]))
    files=[root.parent/'paper'/'paper.typ',root.parents[1]/'\u8bba\u6587'/'english'/'paper.typ']
    paper=next((f for f in files if f.exists()),None)
    for no,t in enumerate((tab7,tab8,tab9),7):
        if paper and '--fresh' not in sys.argv:
            section=paper.read_text('utf8').split(f'*Table {no}.*')[0].rsplit('#tbl(',1)[-1]
            assert all(r in section for r in t),t
            print('PASS. Table',no,'matches the archive.')
        else:print(',\n '.join(t))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    a=analyze('gpu')
    if '--small' not in sys.argv:tables(a,analyze('gpu28'))
