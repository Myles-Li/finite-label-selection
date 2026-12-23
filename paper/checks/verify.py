"""Run the mathematical tests and compare their results to the manuscript."""
from fractions import Fraction as F
from pathlib import Path
import csv, hashlib, os, re, subprocess, sys
import xml.etree.ElementTree as ET
from rank import loss

if not __debug__:
    raise RuntimeError("Use Python without -O or -OO.")
if sys.platform == 'win32':
    import ctypes
    ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x40)

base = Path(__file__).resolve().parent
root = base.parent
sys.path.insert(0, str(root))
from figure import svg
from saddle_figure import svg as saddle_svg

log = []
def emit(line):
    log.append(line)
    print(line, flush=True)

def read_csv(name):
    with (base/name).open('r',encoding='utf8',newline='') as f:
        return list(csv.DictReader(f))

def check_table_one(src):
    pairs = read_csv('pairs.csv')
    assert len(pairs) == 25
    rates = []
    for name in ('Heads','Tails'):
        line = next(s for s in src.splitlines() if s.strip().startswith('['+name+']'))
        sets = re.findall(r'\[([^]]+)\]',line)[1:4]
        label = {int(i):j for j,block in enumerate(sets) for i in block.split(',')}
        assert sorted(label) == list(range(1,6))
        counts = [0]*5
        for row in pairs:
            a,b = int(row['first']),int(row['second'])
            out = a if label[a] >= label[b] else b
            assert int(row[name.lower()+'_output']) == out
            counts[out-1] += 4
        assert counts == list(map(int,re.findall(r'(\d+)%',line)))
        rates.append(counts)
    target = next(s for s in src.splitlines() if '*Target after mixing*' in s)
    assert [F(a+b,2) for a,b in zip(*rates)] == list(map(int,re.findall(r'(\d+)%',target))) == [6,12,20,28,34]
    d = F(1,250)
    assert F(19,100)-F(5,2)*d+F(50,3)*d*d > F(18,100)
    assert 1-d+F(6,2000) == F(999,1000)

def check_curves(src):
    def grid(*xs):
        return [F(0), *(F(t,200) for t in xs), F(1)]
    fixed = grid(40,120)
    grids = (grid(28,105),grid(48,137))
    ends = sorted(set(grids[0]+grids[1]))
    mean = lambda x:sum(loss(g,x,2) for g in grids)/2
    lines = [s for s in src.split('*Table 2.*')[0].splitlines() if re.match(r'\s*\[[.0-9]+ to ',s)]
    assert len(lines) == 5
    peaks = []
    for line,l,r in zip(lines,ends,ends[1:]):
        cell,a,b,peak = re.findall(r'\[([^]]+)\]',line)
        assert list(map(F,cell.split(' to '))) == [l,r]
        slope = (mean(r)+r*r-mean(l)-l*l)/(r-l)
        intercept = mean(l)+l*l-l*slope
        vertex = min(r,max(l,slope/2))
        peaks.append(mean(vertex))
        assert [F(t.strip('$')) for t in (a,b,peak)] == [slope,intercept,peaks[-1]]
    assert max(peaks) == F(6249,160000) < F(1,25)
    assert '6249/160000 < 1/25' in src
    drawing = (root/'profiles.svg').read_bytes()
    assert svg().encode('ascii') == drawing
    polys = [e.attrib['points'].split() for e in ET.fromstring(drawing)
             if e.tag.endswith('polyline') and len(e.attrib['points'].split())>2]
    assert len(polys)==5 and all(len(row)==801 for row in polys)
    for j in range(801):
        x = F(j,800)
        vals = (x*x,x*x+loss(fixed,x,2),loss(grids[0],x,2),loss(grids[1],x,2),mean(x))
        for i,(poly,val) in enumerate(zip(polys,vals)):
            px,py = map(F,poly[j].split(','))
            assert abs(px-((50 if i<2 else 584)+440*x)) <= F(51,10**6)
            assert abs(py-(279-224*val/(1 if i<2 else F(2,25)))) <= F(51,10**6)
    emit('Tables 1 and 2, five quadratic pieces and 4,005 plotted points agree.')

def position_test():
    from itertools import product
    probs = (F(1,4),F(1,2),F(1,4))
    rows = [(i,int(i>0),v) for i,v in enumerate(probs)]
    cols = [(0,0,F(1,4)),(1,0,F(1,4)),(1,1,F(1,4)),(2,1,F(1,4))]
    direct = [F(0)]*3
    for (i,a,w),(j,b,v) in product(rows,cols):
        if a or b:
            direct[j if b else i] += w*v
    assert direct == [0,F(1,2),F(3,8)]
    assert 17 < (32*(F(7,8)-F(1,50))-23)**2
    emit('Position-specific example: direct masses 0, 1/2, 3/8. Replacement mass 1/8.')

def main():
    for script in ['latex.py','audit.py','second.py','projection.py','saddle.py','threshold.py','shared.py']:
        r = subprocess.run([sys.executable,'-B',str(base/script)],cwd=base,
                           capture_output=True,text=True,encoding='utf8',
                           env=dict(os.environ,PYTHONUTF8='1'))
        if r.returncode:
            raise RuntimeError(r.stdout+r.stderr)
        emit(r.stdout.strip())
    src = (root/'paper.typ').read_text('utf8')
    assert not re.search(r'[\u3400-\u9fff]|\banonymous\b|\bauthor\s*:|Equation @',src,re.I)
    assert src.count('#refrow(') == 15 and src.count('#pagebreak()') == 33
    assert len(set(re.findall(r'"(https://[^"]+)"',src))) == 18
    assert src.index('Abstract.') < src.index('Table 1.') < src.index('2. Model') < src.index('Theorem 1.')
    check_table_one(src)
    check_curves(src)
    position_test()
    import math
    root3=math.sqrt(3);r=3/(2+4*root3);l=.25+5*r/12;h=.75+r/6
    cert=read_csv('saddle.csv')
    for row in cert:
        assert float(row['lower_outward'])<r*r/3<float(row['upper_outward'])
    assert cert[-1]['intervals']=='2048' and all(cert[-1][k] in src for k in ('lower_outward','upper_outward'))
    assert len(read_csv('threshold.csv'))==15
    assert all(z in src for z in ['Theorem 4A','Corollary 4B','Theorem 4C','4025/107136','31582180157/838860800000','8,388'])
    drawing=(root/'saddle.svg').read_bytes()
    assert saddle_svg().encode('ascii')==drawing
    figs=[e.attrib['points'].split() for e in ET.fromstring(drawing) if e.tag.endswith('polyline') and len(e.attrib['points'].split())==1001]
    assert len(figs)==2
    # Integrate the two hinges in the knot variable using Simpson's rule.
    # The integrands on their positive intervals have degree at most three.
    for j in range(1001):
        x=j/1000
        def integrate(b,fun):
            return b*(fun(0)+4*fun(b/2)+fun(b))/(6*r)
        knot=lambda a:l+(2*a-a*a)/(4*r)
        t=1-math.sqrt(1-4*r*(min(h,max(l,x))-l))
        z=r*r/3-x*x+integrate(min(x,r),lambda a:(a+knot(a))*(x-a))+integrate(t,lambda a:(1-a)*(x-knot(a)))
        w=float(loss([F(0),F(1,5),F(3,5),F(1)],F(j,1000),2))
        for f,val in zip(figs,(w,z)):
            xx,yy=map(float,f[j].split(','))
            assert abs(xx-75-850*x)<.000051 and abs(yy-275+5500*val)<.000051
    emit('Figure 2: 2,002 plotted points agree with the independent calculation.')
    plans = read_csv('plans.csv')
    assert len(plans) == 120 and sum(int(r['swaps']) for r in plans) == 84
    assert sum(int(r['events']) for r in plans) == 29393
    def interior(row):
        knots = {F(x) for part in row['lottery'].split('|') for x in part.split('@')[1].split(',')}
        return F(row['cutoff']) not in knots
    assert sum(map(interior,plans)) == 95
    assert all(F(r['direct']) <= F(r['hit']) <= 1-F(r['full_deficit']) for r in plans)
    report = '\n'.join(log)
    for pair in [('inequalities checked: 2880','2,880'),('signed isolation identities: 225','225 tests'),
                 ('24 54 396','396 marked paths'),('120 29393 84 95','29,393'),
                 ('84','84 exchanges'),('95','95 cutoffs')]:
        assert pair[0] in report and pair[1] in src
    for fraction in ('3817/4200','1423/1800','865063/1125000','9639083168/11853515625'):
        assert fraction in src and fraction in report
    for name in ['paper.tex','paper.typ','profiles.pdf','saddle.pdf','profiles.svg','saddle.svg','checks/pairs.csv','checks/plans.csv','checks/saddle.csv','checks/threshold.csv','FiniteLabels.lean','lean-check.txt','output/pdf/finite-labels-en.pdf']:
        f = root/name
        if f.exists():
            emit(name+' SHA256 '+hashlib.sha256(f.read_bytes()).hexdigest())
    emit('PASS. Finite checks and source comparisons completed.')
    (base/'results.txt').write_bytes(('\n'.join(log)+'\n').encode('utf8'))

if __name__=='__main__':
    main()
