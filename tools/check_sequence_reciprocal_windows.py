"""Independent denominator-first and composition audit. Komorebi P."""
from functools import lru_cache
from fractions import Fraction
from math import comb,factorial
from pathlib import Path
import argparse,hashlib,json,subprocess,sys
from sequence_reciprocal_windows import enrich,SOURCE
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(20000)
ROOT=Path(__file__).resolve().parents[1]
ATLAS_SOURCE='collection/demonstrations/SEQUENCE_SHAPES.html#reciprocal-growth'
REGISTRY_SOURCE='https://github.com/KomorebiP/The-Komorebi-Program/blob/62973b08e84a71db189423e1fff67de56409fc96/monographs/special-functions/supporting-sources/projector-special-functions-registry/Projector_Special_Functions_Registry.tex'

@lru_cache(maxsize=None)
def independent(N,r,count):
 weights=[[comb(N*n,N*k) for k in range(n+1)] for n in range(count)]
 d=[1]+[0]*(count-1)
 for _ in range(r):d=[sum(weights[n][k]*d[n-k]*(-1)**k for k in range(n+1)) for n in range(count)]
 a=[1]
 for n in range(1,count):a.append(-sum(weights[n][k]*d[k]*a[n-k] for k in range(1,n+1)))
 return tuple(a)

def compositions(n):
 if n==0:yield ();return
 for first in range(1,n+1):
  for tail in compositions(n-first):yield (first,*tail)

def composition_value(N,r,n):
 total=Fraction(0)
 for parts in compositions(n):
  denominator=1
  for q in parts:denominator*=factorial(N*q)
  total+=Fraction((-1)**(n+len(parts))*comb(r+len(parts)-1,len(parts)),denominator)
 value=total*factorial(N*n);assert value.denominator==1
 return value.numerator

def fixture(catalogue=None):
 expected={};originals=[];composition_checks=0
 for N in range(2,17):
  for r in range(1,9):
   atlas=N<=8 and r<=3;identifier=f'KSEQ-{(N-2)*3+r:06d}' if atlas else f'KFOR-R-{N:02d}-{r:02d}'
   values=independent(N,r,96)
   for n in range(11):assert composition_value(N,r,n)==values[n];composition_checks+=1
   size=64 if atlas else 24
   row=dict(id=identifier,kind='reciprocal' if atlas else 'reciprocal power',collection='atlas' if atlas else 'formulas',offset=0,index_symbol='n',N=N,power=r,terms=list(map(str,values[:size])),source=ATLAS_SOURCE if atlas else REGISTRY_SOURCE,formulas=[])
   if not atlas:row.update(degree=f'{N}n',source_degrees=[N*n for n in range(size)])
   originals.append(row);expected[identifier]=list(map(str,values))
 rows=enrich(originals)
 for row in rows:
  payload=[row['id'],row['collection'],row['offset'],row['index_symbol'],row['terms'],row.get('source_degrees')]
  row['record_sha256']=hashlib.sha256(json.dumps(payload,separators=(',',':')).encode()).hexdigest()
 if catalogue:
  actual=json.loads(Path(catalogue).read_bytes());rows=[r for r in actual['entries'] if r.get('reciprocal_constructor_addition')];assert len(rows)==120 and len({r['id'] for r in rows})==120
  for row in rows:assert row['terms']==expected[row['id']][:len(row['terms'])]
 boundaries=[dict(id='KFOR-R-16-08',start=127,count=1,expected=[str(independent(16,8,128)[127])]),dict(id='KSEQ-000001',start=120,count=8,expected=list(map(str,independent(2,1,128)[120:128])))]
 return dict(records=rows,expected=expected,boundaries=boundaries,composition_checks=composition_checks,scope='Complete declared fixtures' if not catalogue else 'Actual retained reader records and source receipts')

def audit(catalogue=None):
 data=fixture(catalogue);run=subprocess.run(['node',str(ROOT/'tools/sequence_reciprocal_windows_bridge.mjs')],input=json.dumps(data),capture_output=True,text=True,encoding='utf-8',timeout=240);assert run.returncode==0,run.stderr
 result=json.loads(run.stdout);assert result['records']==120 and result['exact_values']==11520 and result['rejected_mutations']==360 and result['boundary_windows']==2
 return dict(record_id='SFA-20:finite-audit',status='PASS',evidence='COMPUTATIONAL',assertion_tested='All120 retained reciprocal EGF constructors at compressed indices0..95, complete24/64-term prefixes, ordinary source-degree maps, source and constructor receipts, two boundary windows and360 rejected mutations.',scope=data['scope'],composition_checks=data['composition_checks'],composition_indices=[0,10],browser_engine=result,nonclaims=['Finite agreement does not establish an unrestricted identity.','The formal proof determines the declared sequences; no external OEIS identity or archived endpoint is added.','For power1 the primary inverse recurrences coincide; the ordered-composition check is the additional independent method at indices0..10.'])

if __name__=='__main__':
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--fixture',action='store_true');p.add_argument('--catalogue');p.add_argument('--output',type=Path);args=p.parse_args();result=fixture(args.catalogue) if args.fixture else audit(args.catalogue);raw=json.dumps(result,indent=None if args.fixture else 2)+'\n'
 if args.output:args.output.parent.mkdir(parents=True,exist_ok=True);args.output.write_text(raw,encoding='utf-8',newline='\n')
 print(raw,end='')
