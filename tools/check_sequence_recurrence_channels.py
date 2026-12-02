"""Independent finite arithmetic audit of SFA-11. Author: Komorebi P.

Polynomial coefficients are expanded with binomial coefficients, independently
of the generator's polynomial multiplication. Finite checks are not proofs.
"""
from copy import deepcopy
from itertools import combinations, product
from math import comb
from pathlib import Path
import argparse, json, subprocess
from sequence_recurrence_channels import specifications, config, model, direct_values, channel_catalogue

ROOT = Path(__file__).resolve().parents[1]

def independent_model(c):
    d, r, q, u, v = (c[k] for k in ('d','r','q','u','v'))
    p, den = [0]*(2*d), [0]*(2*d+1)
    for ell in range(2*d+1):
        den[ell] = comb(2*d,ell)*r**ell
        if d <= ell: den[ell] -= u*q*comb(d,ell-d)*r**(ell-d)
    den[2*d] -= v*q*q
    for j, w in enumerate(c['weights']):
        for ell in range(2*d-j):
            p[j+ell] += w*c['alpha'][j]*comb(2*d-j-1,ell)*r**ell
        for ell in range(d-j):
            p[j+d+ell] += w*(c['beta'][j]-u*c['alpha'][j])*q*comb(d-j-1,ell)*r**ell
    for a in (p,den):
        while len(a)>1 and not a[-1]: a.pop()
    return p, den

def expand(p, q, count):
    assert q[0] == 1
    out=[]
    for n in range(count):
        out.append((p[n] if n<len(p) else 0)-sum(q[k]*out[n-k] for k in range(1,min(n,len(q)-1)+1)))
    return out

def cases():
    out=[dict(name=name,config=c) for name,c in specifications()]
    for d,r,q,(u,v) in product(range(1,9),(-2,0,2),(-1,0,2),((0,0),(1,2),(2,-1),(-2,1))):
        out.append(dict(name=f'grid-{d}-{r}-{q}-{u}-{v}',config=config(d,r,q,u,v,[(j%3)-1 for j in range(d)],[(j%4)-2 for j in range(d)],[2-j%5 for j in range(d)])))
    out.append(dict(name='all-zero',config=config(8,12,-12,12,-12,[0]*8,[0]*8,[0]*8)))
    out.append(dict(name='maximum-scalar',config=config(1,-12,12,12,12,[12],[12],[12])))
    return out

def fixture():
    rows=[]
    for item in cases():
        p,q=independent_model(item['config'])
        rows.append(dict(**item,expected=list(map(str,expand(p,q,128)))))
    return dict(cases=rows,records=deepcopy(channel_catalogue()))

def convolve(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]+=x*y
    while len(out)>1 and not out[-1]:out.pop()
    return out

def audit():
    data=fixture(); comparisons=0
    for row in data['cases']:
        c=row['config'];p,q=independent_model(c);m=model(c)
        assert list(map(int,m['p']))==p and list(map(int,m['q']))==q,row['name']
        values=direct_values(c,128)
        assert list(map(str,values))==row['expected'],row['name']
        assert m['seeds']==row['expected'][:2*c['d']]
        for n in range(2*c['d'],128):
            assert values[n]+sum(q[k]*values[n-k] for k in range(1,len(q)))==0
        comparisons+=128
    # Exact polynomial cross-products, not a finite-prefix distinctness claim.
    unequal=0
    for (_,a),(_,b) in combinations(specifications(),2):
        pa,qa=independent_model(a);pb,qb=independent_model(b)
        assert convolve(pa,qb)!=convolve(pb,qa)
        unequal+=1
    relations=0;summands=0
    records={r['id']:r for r in data['records']}
    for target in records.values():
        edge=target['library_relations'][0];source=records[edge['source_id']];delta=edge['shift']
        for n in range(128):
            source_values=next(x['expected'] for x in data['cases'] if x['config']==source['construction_parameters'])
            target_values=next(x['expected'] for x in data['cases'] if x['config']==target['construction_parameters'])
            assert sum(comb(n,k)*delta**(n-k)*int(source_values[k]) for k in range(n+1))==int(target_values[n])
        for row in edge['examples']:
            assert sum(int(t['coefficient'])*int(source['terms'][t['source_index']]) for t in row['summands'])==int(target['terms'][row['target_index']])
            summands+=len(row['summands'])
        relations+=1
    controls=[]
    c=specifications()[1][1];correct=direct_values(c,16)
    # The old block grammar binomial(n,m) must not replace binomial(n,k).
    unshifted=direct_values({**c,'r':0},16)
    wrong=[sum(comb(n,k//c['d'])*(-c['r'])**(n-k)*unshifted[k] for k in range(n+1)) for n in range(16)]
    assert correct!=wrong
    controls.append('old-block-binomial-index')
    for key in ('r','q','u','v'):
        bad=deepcopy(c);bad[key]+=1;assert direct_values(bad,16)!=correct;controls.append('changed-'+key)
    for key in ('alpha','beta','weights'):
        bad=deepcopy(c);bad[key][0]+=1;assert direct_values(bad,16)!=correct;controls.append('changed-'+key)
    p,q=independent_model(c)
    for key in ('p','q'):
        bp,bq=p[:],q[:];(bp if key=='p' else bq)[1]+=1
        assert expand(bp,bq,16)!=correct;controls.append('changed-polynomial-'+key)
    assert correct[1:]!=correct[:-1];controls.append('shifted-index')
    run=subprocess.run(['node',str(ROOT/'tools/sequence_recurrence_channels_bridge.mjs')],input=json.dumps(data),text=True,encoding='utf-8',capture_output=True,timeout=90)
    if run.returncode:raise AssertionError(run.stderr)
    bridge=json.loads(run.stdout);assert bridge['values']==comparisons
    return dict(record_id='SFA-11:finite-audit',status='PASS',evidence='COMPUTATIONAL',cases=len(data['cases']),indices=[0,127],python_exact_values=comparisons,browser_exact_values=bridge['values'],exact_pairwise_unequal_rational_functions=unequal,scope_of_distinctness='Only the twelve declared functions; not the predecessor corpus or parameter family',relations=relations,relation_index_checks=relations*128,worked_rows=relations*4,worked_summands=summands,rejected_arithmetic_mutations=controls,browser_checks=bridge,nonclaims=['No OEIS identification','No historical novelty','No minimal recurrence order','Finite checks do not prove the theorems'])

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--output',type=Path);parser.add_argument('--fixture',type=Path);args=parser.parse_args()
    if args.fixture:
        args.fixture.write_text(json.dumps(fixture(),ensure_ascii=False,separators=(',',':'))+'\n',encoding='utf-8',newline='\n')
    else:
        result=audit();raw=json.dumps(result,indent=2)+'\n'
        if args.output:args.output.write_text(raw,encoding='utf-8',newline='\n')
        print(raw)
