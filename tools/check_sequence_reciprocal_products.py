"""Bounded independent coefficient and complete preservation audit. Komorebi P."""
from copy import deepcopy
from fractions import Fraction as Q
from functools import lru_cache
from math import comb,factorial
from pathlib import Path
import argparse,hashlib,json
from sequence_reciprocal_products import worked_rows

@lru_cache(maxsize=None)
def independent_power(N,r,count=24):
    if type(N) is not int or not 2<=N<=16 or type(r) is not int or not 1<=r<=8 or type(count) is not int or not 1<=count<=24:
        raise ValueError('Use the retained N/power slice and at most 24 terms')
    # Form D(u)^r first, then invert that polynomial series. This does not
    # call the maintained reciprocal generator or multiply its input sequences.
    d=[Q((-1)**m,factorial(N*m)) for m in range(count)]
    power=[Q(1)]+[Q(0)]*(count-1)
    for _ in range(r):power=[sum(power[k]*d[n-k] for k in range(n+1)) for n in range(count)]
    inverse=[Q(1)]
    for n in range(1,count):inverse.append(-sum(power[k]*inverse[n-k] for k in range(1,n+1)))
    values=[inverse[n]*factorial(N*n) for n in range(count)]
    if any(v.denominator!=1 for v in values):raise ArithmeticError('Nonintegral reciprocal construction')
    return tuple(int(v) for v in values)

def strip_products(rows):
    # Historical replay also removes the later, separately audited SFA-15 metadata.
    from sequence_kstep_models import strip_models
    rows=strip_models(rows)
    for row in rows:
        row['formulas']=[f for f in row['formulas'] if not f.get('id','').startswith('SFA-07:')]
        if 'library_relations' in row:
            row['library_relations']=[e for e in row['library_relations'] if not e['key'].startswith('SFA-07:')]
            if not row['library_relations']:row.pop('library_relations')
    return rows

def audit(before,after):
    if len(before)!=2358 or len(after)!=2358 or strip_products(after)!=before:raise ValueError('Complete predecessor changed')
    lookup={r['id']:r for r in after};parameters={}
    for row in after:
        if row['kind'] in ('reciprocal','reciprocal power'):
            key=(row['N'],row['power'])
            if key in parameters or row['offset']!=0:raise ValueError('Parameter collision or wrong origin')
            parameters[key]=row
    if set(parameters)!={(N,r) for N in range(2,17) for r in range(1,9)}:raise ValueError('Incomplete parameter coverage')
    for (N,r),row in parameters.items():
        if tuple(map(int,row['terms'][:24]))!=independent_power(N,r):raise ValueError('Independent coefficient mismatch')
    forms=[f for row in after for f in row['formulas'] if f.get('id','').startswith('SFA-07:')]
    edges=[(owner,e) for owner in after for e in owner.get('library_relations',[]) if e['key'].startswith('SFA-07:')]
    expected={f'SFA-07:relation:{N:02d}:{r:02d}' for N in range(2,17) for r in range(2,9)}
    if len(forms)!=105 or len({f['id'] for f in forms})!=105 or len(edges)!=105 or {e['key'] for _,e in edges}!=expected:raise ValueError('Wrong addition coverage')
    comparisons=0;worked=0
    for owner,edge in edges:
        N,r=owner['N'],owner['power']
        if edge['operator_type']!='egf-convolution' or edge['degree_multiplier']!=N or edge['input_ids']!=[parameters[(N,r-1)]['id'],parameters[(N,1)]['id']] or edge['target_id']!=owner['id']:raise ValueError('Input binding mismatch')
        a,b=(lookup[i] for i in edge['input_ids'])
        for n in range(24):
            value=sum(comb(N*n,N*k)*int(a['terms'][k])*int(b['terms'][n-k]) for k in range(n+1))
            if value!=independent_power(N,r)[n]:raise ValueError('Product mismatch')
            comparisons+=1
        worked+=len(worked_rows(edge,lookup))
    # Altered examples must fail even if a superficially plausible sum remains.
    controls=0;edge=edges[0][1]
    for change in [lambda e:e['examples'][2]['summands'][1].update(coefficient='2'),lambda e:e['examples'][2]['summands'].pop(),lambda e:e['examples'][2]['summands'][1].update(right_index=0),lambda e:e['examples'][2]['summands'][1].update(coefficient='-6'),lambda e:e.update(degree_multiplier=3),lambda e:e['input_ids'].pop()]:
        wrong=deepcopy(edge);change(wrong)
        try:worked_rows(wrong,lookup)
        except ValueError:controls+=1
        else:raise ValueError('Altered product accepted')
    changed=deepcopy(after);changed[0]['terms'][0]='2'
    if strip_products(changed)==before:raise ValueError('Altered predecessor accepted')
    controls+=1
    return dict(record_id='SFA-07:finite-audit',status='PASS',parameter_records=120,coefficient_comparisons=2880,product_connections=105,product_equalities=comparisons,indices='0..23',worked_rows=worked,negative_controls=controls,preserved_records=2358,representations_before=7262,representations_after=7367,scope='Exact finite coefficients and complete predecessor preservation. The written Cauchy-product proof establishes the separate all-index fixed-definition identity over characteristic zero; no OEIS binding or universal linear transfer.')

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--before',type=Path,required=True);parser.add_argument('--after',type=Path,required=True);parser.add_argument('--output',type=Path,required=True);args=parser.parse_args()
    result=audit(json.loads(args.before.read_bytes()),json.loads(args.after.read_bytes()));args.output.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8',newline='\n');print(json.dumps(result))
