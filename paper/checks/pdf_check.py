"""Optional PDF-level audit. Validated with pypdf 7.4.0."""
import hashlib
import re
import unicodedata
from pathlib import Path
from pypdf import PdfReader

if not __debug__:
    raise RuntimeError("Use Python without optimization.")
root = Path(__file__).resolve().parents[1]
source = (root/'paper.typ').read_text('utf8')
file = root/'output/pdf/finite-labels-en.pdf'
doc = PdfReader(file)
title = re.search(r'#let title = "([^"]+)"',source)[1]
assert doc.metadata.title == title and not doc.metadata.author
assert not doc.xmp_metadata or not doc.xmp_metadata.dc_creator
assert not re.search(r'(?i)\bauthor\s*:',source)
pages = [' '.join(unicodedata.normalize('NFKC',page.extract_text()).split()) for page in doc.pages]
assert len(pages) == 34
# Letter spacing in the running category can appear as spaces in extracted text.
assert pages[0].replace(' ','').startswith('PROBABILITYANDINFORMATIONTHEORY'+title.replace(' ','')+'Abstract.')
for i,body in enumerate(pages,1):
    assert len(body)>1500 and body.endswith(f' {i} / 34')
    assert not re.search(r'[\u3400-\u9fff\ufffd\u0307]|\banonymous\b|Equation Equation|\?\?',body,re.I)
    assert not re.search(r'\b[A-Za-z]:[\\/]',body)
for s in ('Heads 1 2, 3 4, 5 4% 16% 16% 32% 32%', 'Tails 1, 2 3, 4 5 8% 8% 24% 24% 36%',
          'Target after mixing 6% 12% 20% 28% 34%'):
    assert s in pages[0]
assert 'Figure 1.' in pages[2] and 'Theorem 1.' in pages[2]
for line in source.split('*Table 2.*')[0].splitlines():
    if re.match(r'\s*\[[.0-9]+ to ',line):
        row = ' '.join(t.strip('$') for t in re.findall(r'\[([^]]+)\]',line))
        assert row in pages[8].replace('−','-')
assert 'v ⋅ (p − a)' in pages[21]
assert 'Proposition 6.' in pages[22] and 'original list' in pages[22]
for t in ('29,393','2,880','225 tests','396 marked paths','0.76894','0.81318','OpenAI Codex'):
    assert t in pages[25]
refs = set(re.findall(r'"(https://[^"]+)"',source))
linked = {str(a.get_object()['/A']['/URI']) for page in doc.pages for a in page.get('/Annots',[])
          if '/A' in a.get_object() and '/URI' in a.get_object()['/A']}
assert linked == refs and len(refs)==18
assert pages[-1].count('Source') == 15
report = (root/'checks/results.txt').read_text('utf8')
for name in ['output/pdf/finite-labels-en.pdf','paper.typ','profiles.svg','saddle.svg','checks/pairs.csv','checks/plans.csv','checks/saddle.csv','checks/threshold.csv','FiniteLabels.lean','lean-check.txt']:
    assert name+' SHA256 '+hashlib.sha256((root/name).read_bytes()).hexdigest() in report
for i,terms in [(9,['Theorem 4A','0.03763510394']),(11,['Corollary 4B']),(12,['Theorem 4C']),
                (14,['Figure 2.','0.03763510293956','0.03763510709229','107136','838860800000']),
                (26,['Lean 4.8.0','Lean 4.33.1','Coverage of Proposition 6 is partial','binary64']),(28,['Table 4.','Table 5.','242.56','102.83','121.60']),
                (29,['Table 6.','77.5967%','106','22']),
                (30,['Table 7.','Table 8.','79.1630%','77.5958%','360.01','464.54']),
                (31,['Table 9.','423.62','431.06','replay']),
                (32,['Table 10.','144 pairs','75.6%','87.4%','0.953 to 1.032','0.974 to 1.051'])]:
    for term in terms:assert term in pages[i],(i+1,term)
data = source.split('*Table 10.*')[0].rsplit('#tbl(',1)[-1].split('#caption[')[0].splitlines()[1:]
assert len(data) == 6
for line in data:
    row = ' '.join(re.findall(r'\[([^]]+)\]',line))
    assert row and row in pages[32],row
print('PASS. 34 pages, title and metadata, 10 numbered tables, 2 figures, 15 references, 18 linked URLs, 10 file hashes.')
print('No byline or author metadata. Link checks compare PDF destinations with the source offline.')
