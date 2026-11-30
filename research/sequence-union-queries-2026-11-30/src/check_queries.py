"""Independent transposed-relation oracle; never import the JavaScript predicates."""
from pathlib import Path
import argparse,hashlib,importlib.util,json,time
R=Path(__file__).resolve().parents[3]
p=argparse.ArgumentParser();p.add_argument('--selection',required=True,type=Path);p.add_argument('--reader',required=True,type=Path);p.add_argument('--output',required=True,type=Path);p.add_argument('--sut-packet',type=Path,default=R/'publication/research/sequence-union-tail-2026-11-30');a=p.parse_args()
folder=a.sut_packet.resolve();spec=importlib.util.spec_from_file_location('suq_frozen_incoming',folder/'src/check_union.py');checker=importlib.util.module_from_spec(spec);spec.loader.exec_module(checker)
lane,mod,_=checker.load_inputs(folder/'inputs');packet,components=checker.incoming_tables(lane,mod);ids=mod['ids'];positions={rid:i for i,rid in enumerate(ids)}
selection=json.loads(a.selection.read_bytes());reader=json.loads(a.reader.read_bytes());assert reader['source_models_sha256']==checker.MODEL_SHA and reader['moduli']==checker.MODULI
scopes=['modular-any','typed-full','typed-tail'];assert reader['scopes']==scopes
started=time.monotonic()
def rational(i,j):
 s=lane['labels'][i];t=lane['labels'][j];c=t[2] is None or s[2] is not None and s[2]<=t[2];spectral=bool((packet[t[5]]>>i)&1)
 return c,c or spectral and s[3]>=t[3],c or spectral
def admitted(i,j,m):
 for q in mod['moduli'][str(m)]['factors']:
  info=mod['prime_powers'][str(q)];c=info['classes'][j]
  if c<0 or not((components[q][c]>>i)&1):return False
 return True
def eligible(i,j,m):return all(mod['prime_powers'][str(q)]['classes'][k]>=0 for q in mod['moduli'][str(m)]['factors'] for k in [i,j])
sets=[]
for source in selection['sources']:
 i=positions[source];columns=[[],[],[]]
 for j,rid in enumerate(ids):
  if j==i:continue
  c,f,t=rational(i,j);m=any(admitted(i,j,q) for q in checker.BASIS)
  for out,allowed in zip(columns,[m,f or m,t or m]):
   if allowed:out.append(rid)
 for scope,column in zip(scopes,columns):sets.append(dict(source=source,scope=scope,count=len(column),ordered_ids_sha256=hashlib.sha256(''.join(f'{rid}\n' for rid in column).encode()).hexdigest()))
 if time.monotonic()-started>150:raise TimeoutError('Independent query oracle reached its cap')
assert sets==reader['targets'],'target-set count or ordered keys disagree'
rows=[]
for source,target in selection['pairs']:
 i=positions[source];j=positions[target];c,f,t=rational(i,j);admit=[admitted(i,j,m) for m in checker.MODULI];elig=[eligible(i,j,m) for m in checker.MODULI];m=any(admit)
 assert m==any(admitted(i,j,p) for p in checker.BASIS)
 rows.append([source,target,sum((1<<k) for k,v in enumerate(admit) if v),sum((1<<k) for k,v in enumerate(elig) if v),c,f,t,m,f or m,t or m])
assert rows==reader['pairs'],'pair membership, eligibility or arithmetic branches disagree'
assert len(sets)==3*len(selection['sources']) and len(rows)==len(selection['pairs'])
result=dict(record_id='SUQ-01:independent-transposed-query-comparison',status='PASS',source_count=len(selection['sources']),target_population=len(ids),target_sets=len(sets),pair_cases=len(rows),scope='Complete target enumeration for the declared selected sources and three scopes; all sixteen modulus eligibility/membership flags for the declared pair cases. Not an all-pair software proof.',source_models_sha256=checker.MODEL_SHA,seconds=round(time.monotonic()-started,3))
with a.output.open('x',encoding='utf8') as out:json.dump(result,out,indent=2);out.write('\n')
print(json.dumps(result))
