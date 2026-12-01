"""Audit source bindings and exact finite values. Author: Komorebi P.

The source parser is reused, not independently reimplemented. Arithmetic uses
a separate postfix interpreter; all-index models use the independent phase
algebra checker. The archived record SHA is a provenance claim from the pinned
database, not an authenticated proof of external sequence identity.
"""
from pathlib import Path
from fractions import Fraction as F
from math import comb,factorial,isqrt
import argparse,hashlib,json
from sequence_context_parser import parse_context
from sequence_formula_blocks import formula_blocks
from sequence_context_catalogue import blocked_context,condition_headers,encode,sha
from check_sequence_context_models import verify_model

def value(tree,n,aliases=None):
    """Postorder stack evaluation, independent of producer evaluator."""
    aliases=aliases or {};cache={};active=set()
    def resolve(name):
        if name in active:raise ValueError('cycle')
        if name not in cache:
            active.add(name);cache[name]=value(aliases[name],n,{k:v for k,v in aliases.items() if k!=name});active.remove(name)
        return cache[name]
    stack=[];tasks=[(tree,False)]
    while tasks:
        t,ready=tasks.pop();op=t[0]
        if op=='const':stack.append(F(t[1],t[2]));continue
        if op=='n':stack.append(F(n));continue
        if op=='symbol':stack.append(resolve(t[1]));continue
        children=t[2:] if op=='call' else t[1:]
        if not ready:
            tasks.append((t,True));tasks.extend((x,False) for x in reversed(children));continue
        args=stack[-len(children):];del stack[-len(children):]
        if op=='neg':z=-args[0]
        elif op=='add':z=args[0]+args[1]
        elif op=='sub':z=args[0]-args[1]
        elif op=='mul':z=args[0]*args[1]
        elif op=='div':z=args[0]/args[1]
        elif op=='pow':assert args[1].denominator==1;z=args[0]**int(args[1])
        elif op=='mod':assert all(a.denominator==1 for a in args) and args[1]>0;z=int(args[0])%int(args[1])
        elif op=='call':
            f=t[1];a=args[0]
            if f=='floor':z=a.numerator//a.denominator
            elif f=='ceil':z=-((-a.numerator)//a.denominator)
            elif f=='sqrt':
                assert a>=0;p,q=isqrt(a.numerator),isqrt(a.denominator);assert p*p==a.numerator and q*q==a.denominator;z=F(p,q)
            else:
                assert all(a.denominator==1 for a in args)
                if f=='factorial':z=factorial(int(a))
                elif f=='binomial':b=int(args[1]);z=comb(int(a),b) if 0<=b<=int(a) else 0
                elif f=='fib':
                    x,y=0,1
                    for _ in range(int(a)):x,y=y,x+y
                    z=x
                else:raise ValueError('unknown function')
        else:raise ValueError('unknown operation')
        stack.append(F(z))
    assert len(stack)==1;return stack[0]

def audit(records,sources):
    owners={r['id']:r for r in sources};assert len(owners)==len(sources)
    counts=dict(records=0,source_labels=len(sources),checked_values=0,alias_substitutions=0,certified_models=0,phase_certificates=0)
    seen=set()
    for r in records:
        assert r['record_id'] not in seen;seen.add(r['record_id']);owner=owners[r['oeis_id']]
        assert r['source_identity']=='CONDITIONAL' and r['verification']=='finite_checked'
        assert r['source_record_sha256']==owner['source_record_sha256'] and r['source_url']=='https://oeis.org/'+r['oeis_id']
        assert sha(encode(r['source_lines']))==r['source_block_sha256']
        blocks=formula_blocks(owner['formulas']);block=next(b for b in blocks if b['lines']==r['source_lines']);assert block['closed'] and not block['diagnostics']
        warnings=blocked_context(owner['formulas']);headers=condition_headers(owner['formulas']);lines={x['line'] for x in block['lines']}
        assert not any(warnings[i] or headers[i] is not None and headers[i] not in lines for i in lines)
        parsed=parse_context(block['body'],owner['offset']);assert parsed==r['parsed']
        assert r['record_id']=='SFA-08:source:'+r['oeis_id']+':'+str(block['first'])+':'+sha(encode(parsed))[:16]
        first=int(parsed['domain']['first_index']);start=first-owner['offset'];terms=owner['terms_csv'].strip(', ').split(',')[start:start+r['checked_terms']]
        assert 20<=r['checked_terms']<=24 and r['training_terms']==12 and r['holdout_terms']==r['checked_terms']-12
        assert r['window']==dict(offset=str(first),terms=terms)
        aliases={a['name']:a['ast'] for a in parsed['aliases']}
        for i,expected in enumerate(terms):
            expanded=value(parsed['expanded_ast'],first+i);original=value(parsed['expression_ast'],first+i,aliases)
            assert expanded==original==int(expected);counts['checked_values']+=1;counts['alias_substitutions']+=bool(aliases)
        if 'model' in r:
            certificate=verify_model(parsed,r['model']);assert certificate==r['model_certificate'];counts['certified_models']+=1;counts['phase_certificates']+=certificate['phase_count']
        else:assert 'model_certificate' not in r
        counts['records']+=1
    assert set(owners)=={r['oeis_id'] for r in records};return dict(record_id='SFA-08:catalogue-audit',status='PASS',counts=counts,new_oeis_admissions=0,scope='Separate finite source arithmetic and exact symbolic phase certificates for parsed expressions. External source identity remains CONDITIONAL. Source parser is reused.')

def read_rows(path):return [json.loads(x) for x in Path(path).read_text(encoding='utf-8').splitlines()]
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--data',type=Path,required=True);p.add_argument('--output',type=Path);a=p.parse_args();report=audit(read_rows(a.data/'candidates.jsonl'),read_rows(a.data/'sources.jsonl'))
    raw=json.dumps(report,indent=2)+'\n'
    if a.output:a.output.parent.mkdir(parents=True,exist_ok=True);a.output.write_text(raw,encoding='utf-8',newline='\n')
    print(raw)
