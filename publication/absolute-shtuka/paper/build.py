"""Komorebi P. Cached offline AMS build of the monograph."""
from pathlib import Path
import os,shutil,subprocess,sys,re,hashlib
ROOT=Path(__file__).resolve().parent
MAIN='Collected'

def compile_book():
    tool=shutil.which('tectonic')
    if not tool:raise SystemExit('Tectonic and a local package cache are required. See README.md.')
    build=ROOT/'build'
    stage=build/'typeset'
    stage.mkdir(exist_ok=True,parents=True)
    for f in (MAIN+'.tex','publication.tex'):
        shutil.copyfile(ROOT/f,stage/f)
    for d in ['chapters','s153','s154','s155','figures']:
        shutil.copytree(ROOT/d,stage/d,dirs_exist_ok=True)
    env=dict(os.environ,SOURCE_DATE_EPOCH='1797206400')
    cmd=[tool,'-C','-k','--keep-logs','--reruns','3','-o','..',MAIN+'.tex']
    job=subprocess.run(cmd,cwd=stage,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (build/'run.txt').write_bytes(job.stdout)
    if job.returncode:
        print(job.stdout.decode('utf8','replace')[-1800:])
        job.check_returncode()
    log=(build/(MAIN+'.log')).read_text(encoding='utf8',errors='replace')
    issues=re.findall(r'(?m)^.*(?:Overfull |Missing character|Warning:|undefined references|multiply defined).*$' ,log)
    if issues:raise SystemExit('\n'.join(issues))
    print('Built',MAIN+'.pdf')
if __name__=='__main__':
    compile_book()
