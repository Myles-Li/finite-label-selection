"""Offline integrity and reproducibility test for a fresh release. No accelerator calls."""
import argparse,hashlib,os,shutil,subprocess,sys,tempfile,re
from pathlib import Path
if not __debug__:
    raise RuntimeError("Enable assertions")
root=Path(__file__).resolve().parent
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--lean',action='store_true',help='Also run Lean 4.8.0 and compare the axiom report')
ap.add_argument('--pdf',action='store_true',help='Rebuild the preprint offline with the verified style and a populated Tectonic cache')
args=ap.parse_args()
record={}
for line in (root/'SHA256SUMS').read_text('ascii').splitlines():
    sha,name=line.split('  ',1)
    assert name not in record and (root/name).resolve().is_relative_to(root)
    record[name]=sha
def integrity(folder):
    for name,digest in record.items():
        assert hashlib.sha256((folder/name).read_bytes()).hexdigest()==digest,name
integrity(root)
print('PASS',len(record),'manifest entries',flush=True)
def proof_sources():
    receipt=(root/'lean/audit.txt').read_text('utf8')
    entries=re.findall(r'^(FiniteLabels(?:\.\w+)?) (\d+) ([0-9a-f]{64})$',receipt,re.M)
    files={'lean/'+n.replace('.','/')+'.lean':sha for n,k,sha in entries}
    assert files=={k:v for k,v in record.items() if k.startswith('lean/') and k.endswith('.lean')}
    assert len(entries)==len(files)>1
    result=f'PASS {len(files)-1} modules and {sum(int(k) for _,k,_ in entries)} named statements'
    assert result in receipt and receipt.rstrip().endswith('PASS Lean kernel replay relative to imports. No external proof checker.')
    assert not any(s in receipt for s in ('sorryAx','warning:','error:'))
    print(result+' in archived report. Verified source hashes only. See lean/README.md to rerun.',flush=True)
proof_sources()
env=dict(os.environ,PYTHONUTF8='1',RAYON_NUM_THREADS='1',LEAN_NUM_THREADS='1',CUDA_VISIBLE_DEVICES='-1')
def run(*cmd):
    print('Running',cmd[-1],flush=True)
    r=subprocess.run(cmd,cwd=tmp,env=env,check=True,capture_output=False,stdout=subprocess.PIPE,
                     text=True,encoding='utf8')
    return r.stdout
with tempfile.TemporaryDirectory() as scratch:
    tmp=Path(scratch)
    for name in record:
        (tmp/name).parent.mkdir(exist_ok=True,parents=True)
        shutil.copyfile(root/name,tmp/name)
    if args.lean:
        log=run('lean','-j','1','paper/FiniteLabels.lean')
        assert log.splitlines()==(tmp/'paper/lean-check.txt').read_text('utf-8-sig').splitlines()[1:]
    if args.pdf:
        style = root/'paper/jmlr2e.sty'
        if not style.is_file():
            raise SystemExit('First run python -B paper/fetch_style.py and python -B paper/build.py')
        shutil.copyfile(style,tmp/'paper/jmlr2e.sty')
        for name in ['paper/figure.py','paper/saddle_figure.py']:
            run(sys.executable,'-B',name)
        run(sys.executable,'-B','paper/build.py','--cached')
    for name in ['paper/checks/verify.py','runtime/rational.py','runtime/summarize.py',
                 'runtime/audit_followup.py','runtime/gpu_summary.py','runtime/batch_check.py']:
        output=run(sys.executable,'-B',name)
        if name=='runtime/batch_check.py':
            assert output.splitlines()==(tmp/'runtime/batch-check.txt').read_text('utf8').splitlines()
        if name=='runtime/gpu_summary.py':
            assert output.splitlines()==(tmp/'runtime/gpu-check.txt').read_text('utf8').splitlines()
    if args.pdf:run(sys.executable,'-B','paper/checks/pdf_check.py')
    integrity(tmp)
print('PASS. Offline calculations and data audits agree with the release.')
print('Standalone Lean 4.8.0 checked:',args.lean,'PDF rebuilt:',args.pdf,'New model calls: none.')
