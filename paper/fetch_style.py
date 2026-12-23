"""Opt in to downloading only the pinned JMLR style. No overwrites."""
import hashlib
from pathlib import Path
from urllib.request import urlopen
from build import STYLE_SHA, STYLE_URL, verify_style

if __name__ == '__main__':
    root = Path(__file__).resolve().parent
    target = root / 'jmlr2e.sty'
    if not target.exists():
        with urlopen(STYLE_URL, timeout=60) as response:
            data = response.read(1000000)
        if hashlib.sha256(data).hexdigest() != STYLE_SHA:
            raise SystemExit('Upstream SHA-256 mismatch. Nothing written.')
        with target.open('xb') as stream:
            stream.write(data)
    verify_style(root)
    print('Verified jmlr2e.sty', STYLE_SHA)
