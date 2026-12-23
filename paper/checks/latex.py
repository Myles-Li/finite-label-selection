"""Compare the LaTeX edition with the retained Typst source. Standard library."""
import hashlib
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def signature(s):
    # Compare symbols in order. Grouping and equivalence still need human review.
    s = re.sub(r'\\(le|ge|to)(?![a-zA-Z])',lambda m:{'le':'<=','ge':'>=','to':'->'}[m[1]],s)
    for a,b in [(r'\mathrel{:=}', ':='), (r'\subseteq', 'subset.eq'),
                (r'\sim', 'tilde.op'), (r'\int', 'integral'), (r'\infty', 'infinity'),
                (r'\cdot', 'dot'), (r'\ldots', '...'), (r'\lceil', 'ceil'),
                (r'\rceil', ''), (r'\mathbf', 'bold'), (r'\mathcal', 'cal')]:
        s = s.replace(a,b)
    s = re.sub(r'\\(?:,|qquad|mathrm|text|left|right|bigl|bigr|t?frac)|thin|quad','',s)
    return re.sub(r'[\\\s{}()"/]', '', s)


def cell(s):
    s = re.sub(r'\\multicolumn\{4\}\{@\{\}l\}\{\\textbf\{([^{}]+)\}\}',r'\1',s)
    s = re.sub(r'~\\ref\{[^:]+:([^}]+)\}',r' \1',s)
    s = s.replace(r'\shortstack{','').replace(r'\\',' ').replace(r'\ ',' ')
    s = s.replace(r'\%', '%').replace('---','—').replace('--','–').replace(r'$\mu$s','µs')
    return re.sub(r'[\\{}$* ]','',s)


def check():
    original = (ROOT/'paper.typ').read_bytes()
    assert hashlib.sha256(original).hexdigest() == '06101fc88753df044d803d52c9dacf19e4750c4f80c415ca30e657c69742c01c'
    ref = original.decode('utf8').split('#labeltext[Abstract.]')[1]
    src = (ROOT/'paper.tex').read_text('utf8')
    assert r'\usepackage[preprint]{jmlr2e}' in src
    assert re.findall(r'\\author\{([^}]*)\}',src)==[''] and r'pdfauthor={}' in src
    assert not re.search(r'\\(?:editor|jmlrheading)\b|anonymous|TODO|[\u3400-\u9fff]',src,re.I)
    assert src.count(r'\begin{equation}')==39 and src.count(r'\begin{equation*}')==18
    def labels(tag):
        return re.findall(r'\\label\{'+tag+r':(.*?)\}',src)
    assert labels('th')==['1','2','3','4','4A','4B','4C','5','6']
    assert labels('eq')==re.findall(r' \$ <(\w+)>',ref)
    assert re.findall(r'\\eqref\{eq:(.*?)\}',src)==re.findall(r'@(\w+)',ref)
    assert labels('sec')==re.findall(r'^=+ (?:Appendix )?((?:\d+|[A-F])(?:\.\d+)?)\. ',ref,re.M)
    assert labels('tab')==list(map(str,range(1,11))) and labels('fig')==['1','2']
    assert re.findall(r'\\includegraphics\[[^]]+\]\{(\w+)\.pdf\}',src)==['profiles','saddle']
    assert src.count(r'\begin{proof}')==ref.count('#proof ')==3
    assert src.count(r'\end{proof}')+src.count(r'\BlackBox')==ref.count('#done')==7
    a = re.findall(r'\$(.*?)\$',ref,re.S)
    b = re.findall(r'\$(.*?)\$|\\begin\{equation\*?\}(?:\\label\{[^}]+\})?(.*?)\\end\{equation\*?\}',
                   src.replace(r'$\mu$s','µs'),re.S)
    assert len(a)==len(b),(len(a),len(b))
    for i,(x,(y,z)) in enumerate(zip(a,b)):
        assert signature(x)==signature(y or z),(i,x,y or z,signature(x),signature(y or z))
    old = re.findall(r'#tbl\(\([^)]+\),(.*?)\)\s*#caption',ref,re.S)
    new = re.findall(r'\\toprule(.*?)\\bottomrule',src,re.S)
    assert len(old)==len(new)==11
    cells=0
    for i,(x,y) in enumerate(zip(old,new)):
        u = [cell(v) for v in re.findall(r'\[([^]]+)\]',x)]
        v = [cell(v) for row in y.replace(r'\midrule','').strip().splitlines()
             if row.strip() for v in row.strip().removesuffix(r'\\').split('&')]
        assert u==v,(i,[(p,q) for p,q in zip(u,v) if p!=q][:3])
        cells+=len(v)
    links = set(re.findall(r'"(https://[^"]+)"',ref))
    assert links==set(re.findall(r'\\href\{([^}]+)\}',src)) and len(links)==18
    cites = re.findall(r'\\cite[tp](?:\[[^]]*\])?\{(.*?)\}',src)
    keys = re.findall(r'\\bibitem\[[^]]+\]\{(.*?)\}',src)
    assert len(keys)==15 and set(keys)==set(','.join(cites).split(','))
    assert 'Coverage of Proposition~\\ref{th:6} is partial.' in src
    print(f'PASS LaTeX comparison. {len(a)} math spans, {cells} cells in 11 tables, 15 references and 18 URLs.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    check()
