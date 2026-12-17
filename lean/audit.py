"""Build the Lean modules from source and check the transitive axiom reports.
Run in the pinned environment with 'lake env python3 -B audit.py --replay'.
"""
from pathlib import Path
import subprocess as sp, sys, os, re, hashlib
root=Path(__file__).resolve().parent
os.chdir(root)
os.environ['LEAN_NUM_THREADS']='1'
# Lake supplies Mathlib paths. Local .olean files are written beside the sources.
paths=os.environ.get('LEAN_PATH','').split(os.pathsep)
if not paths or paths[0]!=str(root):
    os.environ['LEAN_PATH']=os.pathsep.join([str(root),*filter(None,paths)])
src={str(f.with_suffix('')).replace(os.sep,'.'):f for f in [Path('FiniteLabels.lean'), *sorted(Path('FiniteLabels').glob('*.lean'))]}
def run(*args,data=None):
    r=sp.run(args,input=data,text=True,encoding='utf8',capture_output=True)
    if r.returncode or r.stderr or 'warning:' in r.stdout or 'error:' in r.stdout:
        print(r.stdout,r.stderr,flush=True)
        raise SystemExit('failed '+str(args))
    return r.stdout.strip()
ver=run('lean','--version')
assert __debug__ and '4.33.1' in ver
print(ver,flush=True)
print('Mathlib 0df444a360eaa60ab8c11dca51a86af692955474',flush=True)
seen=set()
allnames=[]
def visit(name):
    if name in seen:return
    file=src[name]
    body=file.read_text('utf8')
    for dep in re.findall(r'^import (FiniteLabels\.\w+)',body,re.M):
        visit(dep)
    clean=re.sub(r'/-.*?-/|--[^\n]*','',body,flags=re.S)
    assert not re.search(r'\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by)\b',clean),file
    decls=[]
    scope=[]
    for line in clean.splitlines():
        if line.startswith('namespace '):scope.append(line.split()[1])
        if line.startswith('end ') and scope and line.split()[1]==scope[-1]:scope.pop()
        match=re.match(r'^(?:@\[[^]]+\]\s+)?(?:lemma|theorem)\s+([^\s({:]+)',line)
        if match:decls.append('.'.join(scope+[match[1]]))
    allnames.extend(decls)
    run('lean','-j1','-o',str(file.with_suffix('.olean')),str(file))
    seen.add(name)
    print(name,len(decls),hashlib.sha256(file.read_bytes()).hexdigest(),flush=True)
visit('FiniteLabels')
assert seen==set(src),set(src)-seen
assert len(allnames)==len(set(allnames))
report=run('lean','-j1','--stdin',data='import FiniteLabels\n'+'\n'.join('#print axioms '+d for d in allnames)+'\n')
for name in allnames:
    match=re.search(re.escape("'"+name+"'")+r' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])',report)
    assert match,name
    if match[1]:
        assert set(re.split(r',\s*',match[1]))<={'propext','Classical.choice','Quot.sound'},name
print(report,flush=True)
print('PASS',len(seen)-1,'modules and',len(allnames),'named statements',flush=True)
if '--replay' in sys.argv:
    print(run('leanchecker','-v','FiniteLabels'),flush=True)
    print('PASS Lean kernel replay relative to imports. No external proof checker.',flush=True)
