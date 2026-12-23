"""Optional regeneration of the two LaTeX figure inputs from the audited SVGs."""
import json
import os
from pathlib import Path
os.environ['RAYON_NUM_THREADS'] = '1'
import typst

root = Path(__file__).resolve().parent
for name in ('profiles', 'saddle'):
    svg = (root / (name + '.svg')).read_text('utf8')
    src = ('#set document(date:none)\n#set page(width:auto, height:auto, margin:0pt)\n'
           '#image(bytes(' + json.dumps(svg, ensure_ascii=False) + '),format:"svg")')
    pdf, warnings = typst.compile_with_warnings(src.encode('utf8'), ignore_system_fonts=True,
                                                pdf_standards=['1.5'], pdf_tags=False)
    if warnings or not pdf.startswith(b'%PDF-1.5'):
        raise RuntimeError(warnings or pdf[:10])
    (root / (name + '.pdf')).write_bytes(pdf)
