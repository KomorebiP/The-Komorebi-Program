"""Independent bounded exact checks; general identities have separate proofs. Komorebi P."""
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import argparse,json,subprocess
from check_sequence_recurrence_channels import cases,independent_model,expand,convolve
from sequence_recurrence_channels import channel_catalogue
from sequence_prefix_sums import prefix_config,prefix_values,prefix_model,prefix_catalogue,attach_prefix_inverses,WEIGHTS
ROOT=Path(__file__).resolve().parents[1]

def rational_values(p,q,count):
    out=[]
    for n in range(count):out.append((Fraction(p[n] if n<len(p) else 0)-sum(Fraction(q[j])*out[n-j] for j in range(1,min(n+1,len(q)))))/q[0])
    return out

def trim(a):
    while len(a)>1 and a[-1]==0:a.pop()
    return a

def fixture():
    result=[]
    for i,item in enumerate(cases()):
        c=prefix_config(item['config'],WEIGHTS[i] if i<12 else (-12,-2,-1,0,1,2,12)[i%7]);p,q=independent_model(item['config']);r=convolve(q,[1,-c['t']]);expected=expand(p,r,128)
        result.append(dict(name=item['name'],config=c,expected=list(map(str,expected))))
    records=[dict(r) for r in channel_catalogue()]+[dict(r) for r in prefix_catalogue()];attach_prefix_inverses(records)
    models=[]
    # Deliberately nonminimal, signed, nonunit-constant, polynomial and zero cases.
    for i in range(120):
        u=[(i%7)-3,1,(i%3)-1];v=[i%5+1,-2,1];g=[1,i%4-2,1];content=i%3+1
        p=[content*x for x in convolve(u,g)];q=[content*x for x in convolve(v,g)]
        if i%9==0:p=[0]
        if i%11==0:q=[-x for x in q]
        models.append(dict(id=f'SFA-12:audit:model:{i}',offset=i%9-4,p=list(map(str,p)),q=list(map(str,q))))
    for row in prefix_catalogue():models.append(dict(id=row['id'],offset=0,p=row['construction_model']['p'],q=row['construction_model']['q']))
    return dict(cases=result,records=records,models=models)

def audit():
    data=fixture();values=0;relations=0
    for item in data['cases']:
        c=item['config'];actual=prefix_values(c,128);assert list(map(str,actual))==item['expected'],item['name'];m=prefix_model(c);assert rational_values(list(map(int,m['p'])),list(map(int,m['q'])),128)==actual;assert m['seeds']==item['expected'][:2*c['d']+1];values+=128
        base={k:v for k,v in c.items() if k!='t'};p,q=independent_model(base);a=expand(p,q,128)
        for n in range(128):assert actual[n]-c['t']*(actual[n-1] if n else 0)==a[n];relations+=1
    unequal=0
    for a,b in combinations(prefix_catalogue(),2):
        ma,mb=a['construction_model'],b['construction_model'];assert convolve(list(map(int,ma['p'])),list(map(int,mb['q'])))!=convolve(list(map(int,mb['p'])),list(map(int,ma['q'])));unequal+=1
    controls=[];test=data['cases'][4]['config'];correct=prefix_values(test,32)
    assert prefix_values({**test,'t':test['t']+1},32)!=correct;controls.append('changed-prefix-weight')
    m=prefix_model(test);p,q=(list(map(int,m[k])) for k in ('p','q'));bad=q[:];bad[1]+=1
    assert rational_values(p,bad,32)!=correct;controls.append('changed-denominator-coefficient')
    assert correct[1:]!=correct[:-1];controls.append('shifted-local-index')
    base={k:v for k,v in test.items() if k!='t'};p0,q0=independent_model(base)
    assert correct[0]-test['t']*1!=expand(p0,q0,1)[0];controls.append('nonzero-auxiliary-boundary')
    run=subprocess.run(['node',str(ROOT/'tools/sequence_prefix_sums_bridge.mjs')],input=json.dumps(data),capture_output=True,text=True,encoding='utf-8',timeout=90);assert run.returncode==0,run.stderr;js=json.loads(run.stdout);assert js['values']==values
    coefficient_checks=0
    for original,certificate in zip(data['models'],js.pop('reductions')):
        assert certificate['original']==dict(p=original['p'],q=original['q']) and certificate['offset']==original['offset'] and certificate['id']==original['id'];p,q=(list(map(int,original[k])) for k in ('p','q'));g=list(map(int,certificate['factor']));u,v=(list(map(int,certificate['simplified'][k])) for k in ('p','q'))
        assert convolve(g,u)==trim(p[:]) and convolve(g,v)==trim(q[:]);assert convolve(p,v)==convolve(u,q);assert rational_values(p,q,96)==rational_values(u,v,96);coefficient_checks+=96
    return dict(record_id='SFA-12:finite-audit',status='PASS',evidence='COMPUTATIONAL',cases=len(data['cases']),indices=[0,127],python_exact_values=values,browser_exact_values=js['values'],inverse_index_checks=relations,within_batch_unequal_cross_products=unequal,canonical_scope='Only twelve new declared functions, not the full corpus',reduction_models=len(data['models']),reduction_coefficient_checks=coefficient_checks,rejected_arithmetic_mutations=controls,browser=js,nonclaims=['Finite checks do not prove unrestricted identities','No new OEIS binding','No historical novelty','No minimal recurrence order','No modular cancellation conclusion'])

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--output',type=Path);args=parser.parse_args();result=audit();raw=json.dumps(result,indent=2)+'\n'
    if args.output:args.output.parent.mkdir(parents=True,exist_ok=True);args.output.write_text(raw,encoding='utf-8',newline='\n')
    print(raw)
