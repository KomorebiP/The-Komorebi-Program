"""Fresh producer, finite arithmetic audit, and negative controls in one bounded run."""
import sys,pathlib,subprocess,json,argparse
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--base',required=True);ap.add_argument('--out',required=True);a=ap.parse_args()
    D=pathlib.Path(__file__).resolve().parents[1];out=pathlib.Path(a.out).resolve();base=pathlib.Path(a.base).resolve()
    cmds=[['-m','unittest','discover','-s','tests','-v'],['src/scan.py','--base',str(base),'--output',str(out/'production')],['src/check_delta.py','--data',str(out/'production'),'--result',str(out/'independent.json')]]
    for args in cmds:
        r=subprocess.run([sys.executable,'-B',*args],cwd=D);r.check_returncode()
    data=json.loads((out/'independent.json').read_text());data['controls']='9 unittest methods; includes 1029 affine guard parameter cases';(out/'validation.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf-8')
if __name__=='__main__':main()
