"""Check browser coefficients against independent direct expression arithmetic. Komorebi P."""
from pathlib import Path
import argparse,hashlib,json,subprocess,sys,tempfile,time
from sequence_contextual_reading import load,EDITION
from check_sequence_context_catalogue import audit,value

def check(root):
 root=Path(root);rows=load(root);sources=[json.loads(x) for x in (root/EDITION/'data/sources.jsonl').read_text(encoding='utf-8').splitlines()]
 predecessor=audit(rows,sources);lookup={r['record_id']:r for r in rows};models=[r for r in rows if 'model' in r];checked=0;windows=[]
 with tempfile.TemporaryDirectory(prefix='sfa10-values-') as td:
  target=Path(td)/'windows.json';run=subprocess.run(['node',str(root/'tools/sequence_formula_calculator_bridge.mjs'),str(target)],cwd=root,capture_output=True,text=True,encoding='utf-8',timeout=180);assert run.returncode==0,run.stdout+run.stderr;data=json.loads(target.read_bytes())
  assert data['declarations']==len(models)==666 and len(data['windows'])==1332
  visited=set()
  for result in data['windows']:
   row=lookup[result['declaration_id']];start=result['start'];assert row['model_certificate']['model_binding_sha256']==result['model_binding_sha256'];assert result['source_identity']=='CONDITIONAL';assert result['offset']==start and result['local_start']==start-int(row['model']['first_index']);assert len(result['terms'])==result['count'];assert result['formula']['domain']==row['parsed']['domain']
   expected=[str(value(row['parsed']['expanded_ast'],n)) for n in range(start,start+result['count'])];assert result['terms']==expected,(row['record_id'],start,result['terms'],expected)
   visited.add((row['record_id'],start-int(row['model']['first_index'])));checked+=len(expected);windows.append(dict(declaration_id=row['record_id'],start=start,count=result['count'],values_sha256=hashlib.sha256(json.dumps(expected,separators=(',',':')).encode()).hexdigest()))
  assert visited=={(r['record_id'],shift) for r in models for shift in (0,73)}
  bridge_sha=hashlib.sha256(target.read_bytes()).hexdigest()
 return dict(record_id='SFA-10:independent-arithmetic-audit',status='PASS',assertion_tested='For every retained certified declaration, browser rational-coefficient windows agree with separate direct exact AST evaluation at local indices 0..63 and73..80, preserving actual indices and source grade.',declarations=len(models),distinct_models=len({r['model_certificate']['model_binding_sha256'] for r in models}),windows=len(windows),values_checked=checked,window_checks=windows,bridge_output_sha256=bridge_sha,predecessor=predecessor,new_oeis_admissions=0,non_claims=['Finite comparisons do not prove external OEIS identity.','Inherited all-index parsed-expression scope is SFA-08:T3.','Runtime metadata checks do not replace the offline symbolic checker.','No minimal recurrence, new formula or connection endpoint is claimed.'])

if __name__=='__main__':
 parser=argparse.ArgumentParser();parser.add_argument('--output',type=Path,required=True);args=parser.parse_args();started=time.monotonic();result=check(Path(__file__).resolve().parents[1]);result['elapsed_seconds']=time.monotonic()-started;args.output.parent.mkdir(parents=True,exist_ok=True);args.output.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8',newline='\n');print(json.dumps({k:v for k,v in result.items() if k not in ['window_checks','predecessor']}))
