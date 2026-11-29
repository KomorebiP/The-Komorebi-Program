"""Reduced-model audit using binary gcd and dense finite-field Euclid."""
import argparse,gzip,hashlib,json,pathlib,time
from verify_lane_index import PRIMES,MODEL_SHA256
def binary_gcd(a,b):
 while b:
  while a and a.bit_length()>=b.bit_length():a^=b<<(a.bit_length()-b.bit_length())
  a,b=b,a
 return a
def verify(path):
 import sympy
 from sympy.polys.galoistools import gf_gcd
 from sympy.polys.domains import ZZ
 assert sympy.__version__=='1.14.0'
 raw=pathlib.Path(path).read_bytes();assert hashlib.sha256(raw).hexdigest()==MODEL_SHA256
 rows=list(map(json.loads,gzip.decompress(raw).splitlines()));counts={'constant':0,'binary_coprime':0,'prime_coprime':0};primes={};started=time.monotonic()
 for n,row in enumerate(rows):
  p,q=row['p'],row['q'];assert p and q and q[0] and (len(p)==1 or p[-1]) and (len(q)==1 or q[-1])
  if len(p)==1 or len(q)==1:
   assert any(p) or len(q)==1;counts['constant']+=1
  elif p[-1]%2 and q[-1]%2 and binary_gcd(sum((v&1)<<i for i,v in enumerate(p)),sum((v&1)<<i for i,v in enumerate(q)))==1:counts['binary_coprime']+=1
  else:
   for prime in sorted(PRIMES):
    if p[-1]%prime and q[-1]%prime and len(gf_gcd([v%prime for v in reversed(p)],[v%prime for v in reversed(q)],prime,ZZ))==1:primes[prime]=primes.get(prime,0)+1;counts['prime_coprime']+=1;break
   else:raise AssertionError('No degree-preserving certificate for A%06d'%row['id'])
  if n%5000==0:print(json.dumps(dict(checked=n+1,elapsed=time.monotonic()-started)),flush=True)
 assert len(rows)==41013 and sum(counts.values())==41013
 return dict(record_id='UWS-01:reduced-model-audit:v2',status='PASS',models=len(rows),counts=counts,degree_preserving_coprime_primes=primes,models_sha256=MODEL_SHA256,software='SymPy 1.14.0 finite-field Euclid, independent binary gcd for characteristic two',scope='Coprimality over Q[x] of every pinned endpoint presentation by constants or degree-preserving finite-field gcd 1; source identity CONDITIONAL')
def main():
 p=argparse.ArgumentParser();p.add_argument('--models',required=True);p.add_argument('--output',required=True,type=pathlib.Path);a=p.parse_args();report=verify(a.models);a.output.parent.mkdir(parents=True,exist_ok=True);a.output.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8');print(json.dumps(report))
if __name__=='__main__':main()
