"""Komorebi P. Offline integrity, finite replay and optional Lean checks."""
from pathlib import Path
import sys,subprocess,re,json,hashlib,argparse
root=Path(__file__).resolve().parent
if not __debug__:raise SystemExit('Run Python with assertions enabled.')
parser=argparse.ArgumentParser()
parser.add_argument('--lean',action='store_true',help='Also compile with the prepared Lean and Mathlib environment.')
parser.add_argument('--integrity-only',action='store_true',help='Check hashes without replay.')
options=parser.parse_args()
def read(p):return p.read_text(encoding='utf-8-sig')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def report(t):return [s for s in t.splitlines() if 'depends on axioms:' in s or 'does not depend on any axioms' in s]
lines=read(root/'SHA256SUMS').splitlines()
for line in lines:
    expect,name=line.split('  ',1)
    assert sha(root/name)==expect,name
print('SHA-256 entries matched',len(lines),flush=True)
if options.integrity_only:raise SystemExit
lean=root/'lean'
mapping={'Normal':'axioms','Forward':'forward-axioms','Periods':'period-axioms','Binomial':'binomial-axioms','Mixed':'mixed-axioms','Paths':'paths-axioms','Uniform':'uniform-axioms','Kernel':'kernel-axioms'}
count=0
for file,log in mapping.items():
    source=lean/(file+'.lean')
    doc=read(source)
    names=re.findall(r'(?m)^#print axioms (\w+)',doc)
    assert names and not re.search(r'\b(sorry|admit|unsafe|native_decide|axiom)\b',doc)
    saved=read(lean/(log+'.txt'))
    assert 'sorryAx' not in saved
    assert names==[s.split("'")[1].split('.')[-1] for s in report(saved)],file
    count+=len(names)
    if options.lean:
        version=subprocess.check_output(['lean','--version'],cwd=lean,encoding='utf8').strip()
        assert '4.37.0-rc2' in version and '97c12b4b3a30da846df0acb6ea9bedffa21428ea' in version,version
        actual=subprocess.check_output(['lean',source.name],cwd=lean,encoding='utf8')
        assert report(actual)==report(saved),file
print('Compiled declarations' if options.lean else 'Recorded declarations (compiler not invoked)',count,flush=True)
assert count==203
total=0
for sub,test in [('main','normal'),('main','forward'),('main','periods'),('153','checks'),('154','checks'),('155','checks')]:
    directory=root/'checks'/sub
    out=subprocess.check_output([sys.executable,'-B',test+'.py'],cwd=directory)
    value=json.loads(out)
    assert value==json.loads(read(directory/(('finite' if test=='checks' else test)+'.json'))),(sub,test)
    print(sub,test,value['total'],flush=True)
    total+=value['total']
print('Grouped finite checks',total)
unif=root/'checks/156'
results=json.loads(subprocess.check_output([sys.executable,'-B','uniform.py'],cwd=unif))
assert results==json.loads(read(unif/'uniform.json'))
print('Uniform formula controls at',len(results['pairs']),'odd indices and',sum(r['count'] for r in results['one_factor'].values()),'local factors')

decoded=json.loads(subprocess.check_output([sys.executable,'-B','decode.py'],cwd=unif))
assert decoded==json.loads(read(unif/'decode.json'))
print('Independent path decodings with square witnesses',len(decoded))

for stage in ['158','159']:
    path=root/'checks'/stage
    if stage=='158':
        for line in read(path/'SHA256SUMS').splitlines():
            expected,name=line.split('  ',1)
            assert sha(path/name)==expected,name
    data=json.loads(subprocess.check_output([sys.executable,'-B',str(path/'verify.py')],cwd=path))
    assert data==json.loads(read(path/'checks.json')),stage
    print('Reproduced',stage,sorted(data))
