"""SRB-01 literal target codec. Python standard library. Komorebi P."""
import argparse,hashlib,json,re
from pathlib import Path
SCHEMA='SRB01-bundle-v1'
SHA='6ddf5cced9392db4fcda6f550727dff113cb94fbd7d84fdc926dce00319fd7a8'
INDEX='Aligned local indices n>=0 over Q; archived offsets retained as metadata; source identities CONDITIONAL.'
FIELDS={'schema','author','profile','dataset_sha256','index_scope','support','tasks','sources','bank','targets'}
def canonical(obj):return json.dumps(obj,sort_keys=True,separators=(',',':'),ensure_ascii=False).encode('utf-8')
def model_sha(model):return hashlib.sha256(canonical(model)).hexdigest()
def require(ok,reason):
 if not ok:raise ValueError(reason)
def validate_model(m):
 require(type(m) is dict and set(m)=={'id','offset','p','q'},'model shape')
 require(type(m['id']) is str and re.fullmatch(r'A[0-9]{6}',m['id']) is not None,'model id')
 require(type(m['offset']) is int and abs(m['offset'])<=2**53-1,'offset')
 for name in ['p','q']:
  a=m[name];require(type(a) is list and 1<=len(a)<=17,'raw degree cap')
  require(all(type(v) is str and v!='-0' and re.fullmatch(r'-?(0|[1-9][0-9]*)',v) is not None and len(v.lstrip('-'))<=64 for v in a),'integer coefficient')
 require(int(m['q'][0])!=0,'denominator constant')
 return m
def encode(tasks,models,common,support):
 targets={}
 for tid in sorted({t['target'] for t in tasks}):
  m=validate_model(models[tid]);digest=model_sha(m)
  targets[tid]={'kind':'source','sha256':digest,'source':tid} if tid in common else {'kind':'literal','sha256':digest,'model':m}
 return dict(schema=SCHEMA,author='Komorebi P.',profile='literal',dataset_sha256=SHA,index_scope=INDEX,support=support,tasks=[{k:t[k] for k in ['id','source','target']} for t in tasks],sources={},bank={},targets=targets)
def decode(bundle,common=None):
 common=common or {};require(type(bundle) is dict and set(bundle)==FIELDS,'bundle shape')
 require(bundle['schema']==SCHEMA and bundle['author']=='Komorebi P.' and bundle['profile']=='literal' and bundle['dataset_sha256']==SHA and bundle['index_scope']==INDEX,'literal metadata')
 require(bundle['sources']=={} and bundle['bank']=={},'literal has no operator inputs')
 for key,m in common.items():require(validate_model(m)['id']==key,'common id')
 out={}
 for tid,e in bundle['targets'].items():
  if e.get('kind')=='literal':
   require(set(e)=={'kind','sha256','model'},'literal entry shape');m=validate_model(e['model'])
  elif e.get('kind')=='source':
   require(set(e)=={'kind','sha256','source'} and e['source'] in common,'source reference');m=common[e['source']]
  else:raise ValueError('literal entry kind')
  require(m['id']==tid and model_sha(m)==e['sha256'],'literal target identity');out[tid]=m
 require(type(bundle['tasks']) is list and len(bundle['tasks'])<=648,'task cap')
 for t in bundle['tasks']:require(type(t) is dict and set(t)=={'id','source','target'} and t['target'] in out,'task shape')
 require(set(out)=={t['target'] for t in bundle['tasks']},'unrequested target')
 return [out[t['target']] for t in bundle['tasks']]
if __name__=='__main__':
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('bundle',type=Path);ap.add_argument('--common',type=Path);ap.add_argument('--output',type=Path);a=ap.parse_args()
 require(a.bundle.stat().st_size<=8388608,'bundle file cap')
 out=decode(json.loads(a.bundle.read_bytes()),json.loads(a.common.read_bytes()) if a.common else {})
 raw=canonical(out)+b'\n'
 if a.output:
  with a.output.open('xb') as f:f.write(raw)
 else:print(raw.decode('utf-8'),end='')
