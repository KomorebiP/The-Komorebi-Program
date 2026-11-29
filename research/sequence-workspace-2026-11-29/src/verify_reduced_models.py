"""Check the reduced endpoint assumption with finite-field certificates."""
import argparse,gzip,hashlib,json,pathlib
from verify_lane_index import _mod_coprime,PRIMES,MODEL_SHA256
def verify(path):
 raw=pathlib.Path(path).read_bytes();assert hashlib.sha256(raw).hexdigest()==MODEL_SHA256
 rows=list(map(json.loads,gzip.decompress(raw).splitlines()));counts={'constant':0,'modular_coprime':0};primes={}
 for row in rows:
  p,q=row['p'],row['q'];assert p and q and q[0] and (len(p)==1 or p[-1]) and (len(q)==1 or q[-1])
  if len(p)==1 or len(q)==1:
   assert any(p) or len(q)==1;counts['constant']+=1;continue
  for prime in sorted(PRIMES):
   if p[-1]%prime and q[-1]%prime and _mod_coprime(p,q,prime):primes[prime]=primes.get(prime,0)+1;counts['modular_coprime']+=1;break
  else:raise AssertionError('No degree-preserving coprimality certificate for A%06d'%row['id'])
 assert len(rows)==41013 and sum(counts.values())==41013
 return dict(record_id='UWS-01:reduced-model-audit:v1',status='PASS',models=len(rows),counts=counts,degree_preserving_coprime_primes=primes,models_sha256=MODEL_SHA256,scope='Exact coprimality over Q[x] of every pinned endpoint numerator and denominator, by constant cases or degree-preserving modular gcd 1; source identity remains CONDITIONAL')
def main():
 p=argparse.ArgumentParser();p.add_argument('--models',required=True);p.add_argument('--output',required=True,type=pathlib.Path);a=p.parse_args();report=verify(a.models);a.output.parent.mkdir(parents=True,exist_ok=True);a.output.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8');print(json.dumps(report))
if __name__=='__main__':main()
