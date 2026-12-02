"""Independent finite fixed-model checks. General criterion has a separate proof. Komorebi P."""
from fractions import Fraction
from pathlib import Path
from collections import Counter
import argparse,copy,hashlib,json,subprocess,tempfile
ROOT=Path(__file__).resolve().parents[1]
def digest(value):return hashlib.sha256(json.dumps(value,ensure_ascii=False,separators=(',',':')).encode()).hexdigest()
def valuation(p):return next((i for i,v in enumerate(p) if int(v)),None)
def mul(a,b):
 out=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):out[i+j]+=int(x)*int(y)
 while len(out)>1 and out[-1]==0:out.pop()
 return out
def expand(p,q,count=64):
 out=[]
 for n in range(count):out.append((Fraction(int(p[n]) if n<len(p) else 0)-sum(int(q[j])*out[n-j] for j in range(1,min(n+1,len(q)))))/int(q[0]))
 return out
def binding(row,fixture,authored):
 if not authored:return {'kind':'archived','record_id':'SINS-01:rational:'+row['id'],'models_sha256':fixture['models_sha256'],'source_identity':'CONDITIONAL'}
 return {'kind':'authored','collection':'interactive','id':row['id'],'record_id':'SINS-01:interactive:'+row['id'],'record_sha256':row['record_sha256'],'model_sha256':digest([row['id'],row['offset'],row['p'],row['q']]),'source_identity':'DECLARED','proof_sources':list(dict.fromkeys(f['source'] for f in row['formulas']))}
def check(c,source,target):
 try:
  assert c['schema']=='SFA13:fixed-pair-v1' and c['domain']=='Q[[x]]' and c['grammar']=='causal' and c['census_membership'] is False
  assert c['record_id']==':'.join(['SFA-13:fixed-pair',source['id'],source['binding'].get('model_sha256',source['binding'].get('models_sha256')),target['id'],target['binding'].get('model_sha256',target['binding'].get('models_sha256'))])
  for role,expected in [('source',source),('target',target)]:
   got=c[role];assert all(got[k]==expected[k] for k in ['id','offset','p','q','binding']);assert got['valuation']==valuation(got['p']) and int(got['q'][0])!=0
  a,b=valuation(source['p']),valuation(target['p']);allowed=b is None or (a is not None and b>=a);assert c['allowed']==allowed
  if not allowed:assert c['witness'] is None and c['obstruction']=={'source_valuation':a,'target_valuation':b};return True
  w=c['witness'];assert int(w['denominator'][0])!=0
  for role,m in [('source',source),('target',target)]:assert w[role]=={k:m[k] for k in ['id','offset','p','q']}
  assert mul(mul(w['numerator'],source['p']),target['q'])==mul(mul(w['denominator'],target['p']),source['q'])
  return True
 except (AssertionError,KeyError,ValueError,TypeError):return False
def audit(fixture,portable=False):
 from sequence_recurrence_channels import model
 from sequence_prefix_sums import prefix_model
 sources={}
 if not portable:
  from sequence_model_inspector import models
  assert hashlib.sha256((ROOT/'research/sequence-federation-2026-11-28/inputs/rational-models.jsonl.gz').read_bytes()).hexdigest()==fixture['models_sha256']
  sources={m['id']:m for m in models(ROOT)}
 authored=[]
 for row in fixture['authored']:
  assert digest([row['id'],row['collection'],row['offset'],row['index_symbol'],row['terms'],row['source_degrees']])==row['record_sha256'],row['id']
  assert (prefix_model if row['id'].startswith('SFA12') else model)(row['construction_parameters'])==row['construction_model']
  m={**row,**{k:row['construction_model'][k] for k in ['p','q']}};m['binding']=binding(m,fixture,True);assert list(map(str,expand(m['p'],m['q'],24)))==row['terms'];authored.append(m)
 archived=[]
 for row in fixture['archived']:
  if not portable:assert all(row[k]==sources[row['id']][k] for k in ['p','q','offset'])
  archived.append({**row,'binding':binding(row,fixture,False)})
 pairs=[(a,b) for a in authored for b in authored]
 pairs += [p for a in authored for b in archived for p in [(a,b),(b,a)]]
 with tempfile.TemporaryDirectory() as temp:
  inp=Path(temp)/'fixture.json';out=Path(temp)/'certificates.json';inp.write_text(json.dumps(fixture),encoding='utf-8')
  subprocess.run(['node',str(ROOT/'tools/sequence_fixed_pairs_bridge.mjs'),str(inp),str(out)],check=True,capture_output=True,timeout=120)
  raw=out.read_bytes();rows=json.loads(raw)
 assert len(rows)==len(pairs)==864
 counts=Counter();positions=0;rejections=0
 for r,(source,target) in zip(rows,pairs):
  assert r['status'] in ['certified','excluded'];c=r['certificate'];assert check(c,source,target),(source['id'],target['id']);counts[r['status']]+=1
  altered=copy.deepcopy(c);altered['source']['offset']+=1;assert not check(altered,source,target);rejections+=1
  altered=copy.deepcopy(c)
  if c['allowed']:altered['witness']['denominator'][0]='0'
  else:altered['allowed']=True
  assert not check(altered,source,target);rejections+=1
  if c['allowed']:
   a=expand(source['p'],source['q']);b=expand(target['p'],target['q']);h=expand(c['witness']['numerator'],c['witness']['denominator'])
   assert [sum(h[j]*a[n-j] for j in range(n+1)) for n in range(64)]==b;positions+=64
 return {'record_id':'SFA-13:exact-audit','status':'PASS','archive_source_rebound':not portable,'authored_models':len(authored),'archived_fixture_models':len(archived),'ordered_pairs':len(rows),'all_authored_ordered_pairs':576,'mixed_ordered_pairs':288,'outcomes':dict(counts),'independent_series_positions':positions,'series_indices':[0,63],'rejected_mutations':rejections,'certificate_batch_sha256':hashlib.sha256(raw).hexdigest(),'assertion_tested':'864 retained fixed-model pairs; exact polynomial identity/obstruction, binding checks and64 Fraction convolution positions for each admitted pair. Not a census replay or external identity proof.'}
def main():
 p=argparse.ArgumentParser();p.add_argument('--output',type=Path,required=True);p.add_argument('--portable',action='store_true',help='Replay retained fixtures without independently rebinding the six archived records to the full cohort.');a=p.parse_args();result=audit(json.loads((ROOT/'tools/fixtures/sequence-fixed-pairs.json').read_bytes()),a.portable);a.output.parent.mkdir(parents=True,exist_ok=True);a.output.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8',newline='\n');print(json.dumps(result))
if __name__=='__main__':main()
