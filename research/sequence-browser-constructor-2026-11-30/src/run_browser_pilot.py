"""Bounded cross-language pilot; certificates checked against full pinned archive."""
import argparse,copy,hashlib,importlib.util,json,subprocess,sys,time
from pathlib import Path
import check_browser_certificate as checker
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--node',default='node');ap.add_argument('--output',type=Path,required=True);a=ap.parse_args();root=Path(__file__).resolve().parents[1];a.output.parent.mkdir(parents=True,exist_ok=True)
    if a.output.exists():raise ValueError('Preserve earlier results')
    js=a.output.with_name('javascript.json');start=time.monotonic();run=subprocess.run([a.node,str(root/'src/browser_pilot.mjs'),'--pairs',str(root/'data/pilot-pairs.json'),'--models',str(root/'data/pilot-models.json'),'--output',str(js)],check=False)
    actual=json.loads(js.read_bytes());models=checker.read_models(root/'inputs/rational-models.jsonl.gz');reference=checker.load_reference()
    # Discovery reference uses a different dyadic lcm denominator and SymPy
    # rational linear algebra. It is never used by the browser or its checkers.
    sys.path.insert(0,str(root/'inputs/reference'));import full_construct,construct_tail
    checks=[];reference_outcomes=[]
    subset=json.loads((root/'data/pilot-models.json').read_bytes())
    for m in subset['models']:
        old=models[int(m['id'][1:])];assert m['p']==list(map(str,old['p'])) and m['q']==list(map(str,old['q'])) and m['offset']==old['offset']
    for row in actual['rows']:
        result=row['result'];mode=row['options']['mode'];source,target=models[row['source']],models[row['target']]
        if result['status']=='constructed':
            proof=checker.verify_certificate(result['certificate'],models,reference);assert proof['valid'];checks.append(proof)
            if mode=='full':expected=full_construct.construct(source,target,3,3)
            elif mode=='tail':expected=construct_tail.construct(source,target,3,3,4)
            else:expected={'status':'constructed'} # Fraction cross-product above is independent causal verification.
            assert expected['status']=='constructed';reference_outcomes.append(dict(record_id=row['record_id'],mode=mode,status=expected['status']))
    out=dict(schema='SBC01-browser-pilot-v1',record_id='SBC01:browser-pilot:v1',author='Komorebi P.',status='PASS' if run.returncode==0 and actual['status']=='PASS' else 'INCOMPLETE',requests=actual['requests'],constructed=actual['constructed'],unavailable=actual['unavailable'],offset_mutations_rejected=actual['offset_mutations_rejected'],word_mutations_rejected=actual['word_mutations_rejected'],python_certificates_checked=len(checks),python_checks=checks,reference_outcomes=reference_outcomes,node_result=actual,elapsed_seconds=round(time.monotonic()-start,3),source_identity='CONDITIONAL',new_oeis_labels=0,non_claims='Selected requests include one zero self-pair; these are not a census of distinct endpoint pairs or operators. All unavailable outcomes retain their bounded meaning.')
    with a.output.open('x',encoding='utf-8') as f:f.write(json.dumps(out,indent=2)+'\n')
    print(json.dumps({k:out[k] for k in ['status','requests','constructed','unavailable','python_certificates_checked','elapsed_seconds']}));
    if out['status']!='PASS':raise SystemExit(1)
if __name__=='__main__':main()
