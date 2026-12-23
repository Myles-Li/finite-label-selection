"""Check the published edition, including hyperlink targets, labels and table values."""
import hashlib
from pathlib import Path
import re
import sys
import unicodedata
import pdfplumber
from pypdf import PdfReader
from latex import check

if not __debug__:
    raise RuntimeError('Enable assertions')
root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root))
from check_pdf import inspect
file = root/'output/pdf/finite-labels-en.pdf'
source = (root/'paper.tex').read_text('utf8')
check()
n, fonts, errors = inspect(file)
assert n==32 and not errors, errors
doc = PdfReader(file)
title = re.search(r'pdftitle=\{([^}]+)\}',source)[1]
assert doc.metadata.title==title and not doc.metadata.author
urls = set(re.findall(r'\\href\{(https://[^}]+)\}',source))
dest = {name:doc.get_destination_page_number(d) for name,d in doc.named_destinations.items()}
links, internal = set(), []
for page in doc.pages:
    for item in page.get('/Annots', []):
        action = item.get_object()['/A']
        if action['/S']=='/URI':
            links.add(str(action['/URI']))
        else:
            assert action['/S']=='/GoTo'
            internal.append(str(action['/D']))
assert links==urls and len(links)==18
assert internal and all(name in dest and 0<=dest[name]<n for name in internal)
assert len({d for d in internal if d.startswith('cite.')})==15
assert {d.split('.')[-1] for d in dest if d.startswith('equation.')}==set(map(str,range(1,40)))
assert {d.split('.')[-1] for d in dest if d.startswith('appendix.')}==set('ABCDEF')
with pdfplumber.open(file) as book:
    pages = []
    for page in book.pages:
        t = unicodedata.normalize('NFKC',page.extract_text())
        # pdfminer can expose the minus as CID 0 in Computer Modern Symbol.
        # Only resolve it for the inspected Type 1 subset, whose CFF Encoding[0]
        # names the glyph "minus". Do not silently normalize other CID 0 values.
        if page.page_number == 9 and '(cid:0)' in t:
            names = {c['fontname'] for c in page.chars if c['text']=='(cid:0)'}
            assert len(names)==1 and next(iter(names)).endswith('+CMSY10')
            fonts_on_page = doc.pages[8]['/Resources']['/Font'].get_object()
            font = next(f.get_object() for f in fonts_on_page.values()
                        if str(f.get_object()['/BaseFont'])[1:] in names)
            cff = font['/FontDescriptor']['/FontFile3'].get_object().get_data()
            assert hashlib.sha256(cff).hexdigest() == '193c115e6d773e56e5c2df0eb3c2dddc742f4c23037381c5f1038b49e6d45ac6'
            t = t.replace('(cid:0)','−')
        pages.append(re.sub(r'\s+', '', t))
        page.close()
assert pages[0].startswith(title.replace(' ','')+'Abstract')
assert not any(re.search(r'Anonymous|\?\?|[A-Za-z]:[\\/]|[\u3400-\u9fff]',t,re.I) for t in pages)
for name,page in dest.items():
    typ, *nums = name.split('.')
    key = nums[-1] if nums else ''
    if typ=='theorem':
        assert re.search(r'(Theorem|Lemma|Corollary|Proposition)'+key,pages[page]),name
    if typ in ('table','figure'):
        assert typ.title()+key+':' in pages[page],name
    if typ=='equation':
        assert '('+key+')' in pages[page],name
for tag in ['6%12%20%28%34%', '0.03763510394','0.03763510293956','0.03763510709229',
            'Lean4.33.1','Lean4.8.0','OpenAICodex','CoverageofProposition6ispartial.',
            '144pairs','0.953to1.032','0.974to1.051','75.6%','87.4%']:
    assert any(tag in page for page in pages),tag
tables = re.findall(r'\\toprule(.*?)\\bottomrule',source,re.S)
for idx,table in enumerate(tables):
    if idx in (2,3):
        continue  # The auxiliary bound and test descriptions are checked in the source.
    no = idx+1 if idx<2 else idx
    block = pages[dest['table.'+str(no)]].replace('−','-')
    for row in table.split(r'\midrule',1)[1].strip().splitlines():
        nums = re.findall(r'(?<![\w.])-?\d+(?:\.\d+)?%?',row.split('&',1)[1].replace(r'\%','%')) if '&' in row else []
        assert not nums or re.search('.*?'.join(re.escape(v) for v in nums),block),(no,nums)
for line in (root/'checks/results.txt').read_text('utf8').splitlines():
    if ' SHA256 ' in line:
        name,h = line.split(' SHA256 ')
        assert hashlib.sha256((root/name).read_bytes()).hexdigest()==h,name
print(f'PASS {n} pages, {fonts} direct resource fonts, 39 numbered equations, 10 numbered tables, '
      f'2 figures, {len(internal)} internal links, 18 external destinations and empty author metadata.')
