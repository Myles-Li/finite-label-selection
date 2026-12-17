"""Build the manuscript with typst-py. No external resources are needed."""
import os
import sys
from pathlib import Path

if sys.platform == 'win32':
    import ctypes
    ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1), 0x40)
os.environ['RAYON_NUM_THREADS'] = '1'
import typst

root = Path(__file__).resolve().parent
target = root/'output'/'pdf'/'finite-labels-en.pdf'
target.parent.mkdir(parents=True, exist_ok=True)
try:
    doc, warnings = typst.compile_with_warnings(str(root/'paper.typ'), root=str(root), ignore_system_fonts=True)
except Exception as exc:
    print(str(getattr(exc, 'diagnostic', exc))[:2600])
    raise SystemExit(1)
for w in warnings:
    print(str(getattr(w, 'diagnostic', w))[:460])
if warnings:
    raise SystemExit("Resolve the typesetting warnings before distribution.")
target.write_bytes(doc)
print(target.name, len(doc), 'bytes')
