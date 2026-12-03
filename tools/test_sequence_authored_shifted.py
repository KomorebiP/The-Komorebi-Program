"""Independent exact certificate and finite-definition replay. Komorebi P."""
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path
import hashlib,json,unittest
from sequence_authored_shifted import shifted_forms,shifted_relations,shifted_recurrence_values,complete_block_values,_series
from test_sequence_authored_residues import direct_block,kernel_values
from test_sequence_authored_reading import mul,add,scale,shift,power,inverse,binomial_series
FIXTURE=Path(__file__).parent/'fixtures/sequence-authored-algebraic-certificates.json'

# Independent sparse integer polynomial arithmetic; no SymPy at replay time.
def poly(rows):return {tuple(m):c for m,c in rows if c}
def pa(*args):
 out={}
 for a in args:
  for m,c in a.items():out[m]=out.get(m,0)+c
 return {m:c for m,c in out.items() if c}
def ps(a,c):return {m:c*v for m,v in a.items() if c*v}
def pm(a,b):
 out={}
 for (i,j),u in a.items():
  for (k,l),v in b.items():out[i+k,j+l]=out.get((i+k,j+l),0)+u*v
 return {m:c for m,c in out.items() if c}
def pp(a,n):
 out={(0,0):1}
 for _ in range(n):out=pm(out,a)
 return out
def pd(a,axis):
 out={}
 for m,c in a.items():
  if m[axis]:k=list(m);k[axis]-=1;out[tuple(k)]=c*m[axis]
 return out

def check_certificates(data):
 one={(0,0):1};x={(1,0):1};t={(0,1):1}
 for row in data['polynomials']:
  n=row['number'];phi=pa(one,pp(t,2),pp(t,3)) if n==5 else pa(one,ps(pp(t,3),2 if n==20 else 1));r=0 if n==5 else 2 if n==16 else 1
  w=one if n==5 else pa(one,ps(pp(t,2),-1)) if n==16 else pa(one,ps(t,2 if n==20 else 1),ps(pp(t,2),3 if n==20 else 1))
  F=pa(t,ps(pm(x,phi),-1));D=pa(one,ps(pm(x,pd(phi,1)),-1));B=pm(pa(one,ps(t,r)),D)
  identity={}
  for (i,j),c in row['terms']:identity=pa(identity,ps(pm({(i,0):1},pm(pp(w,j),pp(B,3-j))),c))
  assert identity==pm(F,poly(row['certificate_quotient'])),('cubic',n)
  assert sum(c for (i,j),c in row['terms'] if i==0)==0
  derivative=sum(j*c for (i,j),c in row['terms'] if i==0);assert derivative==int(row['constant_branch_derivative']) and derivative!=0
 phi=pa(one,pp(t,2),pp(t,3));F=pa(t,ps(pm(x,phi),-1));D=pa(one,ps(pm(x,pd(phi,1)),-1))
 N1=pa(pm(pd(phi,1),D),pm(pm(x,pd(pd(phi,1),1)),phi))
 N2=pa(pm(pp(D,2),pd(N1,0)),pm(pm(D,phi),pd(N1,1)),ps(pp(N1,2),3))
 p=[{(m[0],0):c for m,c in rows} for rows in data['ode']['polynomials']]
 numerator=pa(pm(p[0],pp(D,4)),pm(pm(p[1],N1),pp(D,2)),pm(p[2],N2))
 assert numerator==pm(F,poly(data['ode']['certificate_quotient'])),'ode'
 return 5

def implicit_coefficients(row,values):
 size=len(values);out=[Q(0)]*size
 for (i,j),c in row['terms']:out=add(out,scale(shift(power(values,j),i),c))
 return out

def auxiliary_series(count,d):
 # Recursive formal substitution, independent of the binomial/Lagrange helper.
 a=[0]*count
 for _ in range(count):
  p=[1]+[0]*(count-1)
  for _ in range(d):p=[sum(p[k]*a[n-k] for k in range(n+1)) for n in range(count)]
  b=[0]+p[:-1];b[1]+=1
  if a==b:return a
  a=b
 raise AssertionError('Auxiliary series did not stabilize')

def connection_checks(count=96):
 data={n:direct_block(n,count) for n in (14,15,16,17,18)};one=[1]+[0]*(count-1);checked=0
 for d in (3,4):
  t=auxiliary_series(count,d);assert t==_series(count,d)
  if d==3:
   kernels=[(15,14,add(one,t)),(14,16,mul(add(one,scale(power(t,2),-1)),inverse(mul(add(one,scale(t,2)),add(add(one,t),power(t,2))))))]
  else:kernels=[(18,17,add(add(one,t),add(power(t,2),power(t,3))))]
  for a,b,k in kernels:assert mul(k,data[a])==data[b];checked+=count
 for edge in shifted_relations():
  a=data[int(edge['source_id'][-2:])];b=data[int(edge['target_id'][-2:])]
  for row in edge['examples']:assert sum(int(v['coefficient'])*a[v['source_index']] for v in row['summands'])==b[row['target_index']]
 return checked

class ShiftedConstructionTests(unittest.TestCase):
 def test_five_exact_polynomial_certificates(self):self.assertEqual(check_certificates(json.loads(FIXTURE.read_bytes())),5)
 def test_five_generating_functions_through127(self):
  data=json.loads(FIXTURE.read_bytes())
  for row in data['polynomials']:
   values=kernel_values([1,0,1,1],128) if row['number']==5 else direct_block(row['number'],128)
   self.assertEqual(implicit_coefficients(row,values),[0]*128,row['number'])
  radical=mul([1,0,-4]+[0]*125,binomial_series([0,0,-8],Q(-3,2),128));self.assertEqual(radical,direct_block(32,128))
 def test_two_regular_recurrences(self):
  self.assertEqual(shifted_recurrence_values(5),kernel_values([1,0,1,1],128));self.assertEqual(shifted_recurrence_values(32),direct_block(32,128))
 def test_four_complete_block_sums(self):
  for n in (15,16,20,31):self.assertEqual(complete_block_values(n),direct_block(n,128))
 def test_three_generating_function_connections_and24_worked_rows(self):self.assertEqual(connection_checks(),288)
 def test_rejected_algebraic_seed_sign_residue_and_index_controls(self):
  data=json.loads(FIXTURE.read_bytes());bad=deepcopy(data);bad['polynomials'][0]['terms'][0][1]+=1
  with self.assertRaises(AssertionError):check_certificates(bad)
  bad=deepcopy(data);bad['ode']['polynomials'][0][0][1]+=1
  with self.assertRaises(AssertionError):check_certificates(bad)
  self.assertNotEqual(shifted_recurrence_values(5)[1:],kernel_values([1,0,1,1],128)[:-1])
  self.assertNotEqual(complete_block_values(15)[1],1) # last residue weight is zero, not one
  self.assertNotEqual(shifted_recurrence_values(32)[1],1) # the odd seed must be zero
  self.assertNotEqual(binomial_series([0,0,8],Q(-3,2),16),direct_block(32,16))
  edge=deepcopy(shifted_relations()[0]);edge['examples'][4]['summands'][0]['source_index']-=1;a=direct_block(15,8);b=direct_block(14,8);row=edge['examples'][4]
  self.assertNotEqual(sum(int(v['coefficient'])*a[v['source_index']] for v in row['summands']),b[4])
  self.assertNotEqual(_series(16,3)[1:],[0]+_series(15,3))
 def test_complete_predecessor_preservation_and_resource_caps(self):
  from sequence_atlas import catalogue
  from sequence_library import library_entries
  rows=library_entries(catalogue());self.assertEqual(len(rows),2394);self.assertEqual(sum(len(r['formulas']) for r in rows),7625)
  forms=[f for r in rows for f in r['formulas'] if f.get('id','').startswith('SFA-06:')];self.assertEqual(len(forms),12);self.assertEqual(len(shifted_relations()),3)
  from sequence_kstep_models import strip_models
  original=strip_models(deepcopy([r for r in rows if not r.get('recurrence_channel_addition') and not r.get('prefix_sum_addition') and not r.get('interleave_addition')]))
  for row in original:
   row['formulas']=[f for f in row['formulas'] if not f.get('id','').startswith(('SFA-06:','SFA-07:'))]
   if 'library_relations' in row:
    row['library_relations']=[e for e in row['library_relations'] if not e['key'].startswith(('SFA-06:','SFA-07:'))]
    if not row['library_relations']:row.pop('library_relations')
  pin=json.loads((Path(__file__).parent/'fixtures/sequence-authored-shifted-predecessor.json').read_bytes());self.assertEqual(hashlib.sha256(json.dumps(original,ensure_ascii=False,sort_keys=True,separators=(',',':')).encode()).hexdigest(),pin['sha256'])
  for bad in (0,129,True,1.5):
   with self.assertRaises(ValueError):shifted_recurrence_values(5,bad)
   with self.assertRaises(ValueError):complete_block_values(15,bad)
if __name__=='__main__':unittest.main()
