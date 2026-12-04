"""Exact normalized reciprocal EGF declarations. Komorebi P."""
from copy import deepcopy

SOURCE='https://github.com/KomorebiP/The-Komorebi-Program/blob/main/research/sequence-closed-forms/RECIPROCAL_WINDOWS.md'
FIELDS=('reciprocal_constructor_addition','construction_parameters','reciprocal_constructor','constructor_source')

def formula(N,r):
 factor='n' if r==1 else f'n+{r-1}k'
 return dict(id=f'SFA-20:formula:reciprocal:{N}:{r}:direct-recurrence',title='Direct recurrence for the normalized EGF values',kind='recurrence',expression=f'a(0)=1; n*a(n)=sum(k=1..n) (-1)^(k+1)*w(n,k)*a(n-k); w(n,k)=(n+({r}-1)*k)*binom({N}n,{N}k), n>=1',latex=rf'\begin{{gathered}}a_0=1,\qquad n\ge1,\\n a_n=\sum_{{k=1}}^n(-1)^{{k+1}}w_{{n,k}}a_{{n-k}},\\w_{{n,k}}=({factor})\binom{{{N}n}}{{{N}k}}.\end{{gathered}}',note=f'This recurrence returns integer values at compressed index n. The ordinary source degree is {N}n, and its factorial normalization is retained. Division by n is exact. The defining EGF and its derivation are retained with the record.',source=SOURCE)

def append_formula(entry,forms):
 if not entry.get('id') or entry.get('kind') not in ['reciprocal','reciprocal power']:return forms
 f=formula(entry['N'],entry['power'])
 return forms if any(x.get('id')==f['id'] for x in forms) else [*forms,f]

def enrich(records):
 result=[];count=0
 for original in records:
  if original.get('kind') not in ['reciprocal','reciprocal power']:result.append(original);continue
  row=dict(original);N,r=row['N'],row['power'];assert 2<=N<=16 and 1<=r<=8 and row['offset']==0
  assert not any(k in row for k in FIELDS)
  row.update(reciprocal_constructor_addition=True,construction_parameters=dict(kind='reciprocal-egf',order=N,power=r),reciprocal_constructor=dict(type='signed-egf-inverse-power',seed='1',normalization='factorial-egf'),constructor_source=SOURCE)
  row['formulas']=append_formula(row,row['formulas']);result.append(row);count+=1
 assert count==120,count
 return result

def strip_reciprocal_windows(records):
 rows=deepcopy(records)
 for row in rows:
  if row.get('reciprocal_constructor_addition'):
   for key in FIELDS:row.pop(key)
  if row.get('kind') in ['reciprocal','reciprocal power'] and row.get('formulas'):row['formulas']=[f for f in row['formulas'] if not f.get('id','').startswith('SFA-20:')]
 return rows
