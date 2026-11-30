"""SBC-01 strict certificate adapter; standard library only. Komorebi P.

Causal identities use independent integer cross-products. Packet identities use
the pinned SUT Fraction checker after strict SBC checks and a metadata-only view
adaptation. No discovery code is imported and no frozen file is modified.
"""
from __future__ import annotations
import argparse
import copy
from fractions import Fraction
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import sys
import time

ROOT=Path(__file__).resolve().parents[1]
SHA='6ddf5cced9392db4fcda6f550727dff113cb94fbd7d84fdc926dce00319fd7a8'
INDEX='Aligned local index; original offsets are metadata, not absolute-index shifts.'
FULL='full aligned local index n>=0; fixed endpoints over Q'
TAIL='eventual aligned local index n>=0; fixed endpoints over Q; finite correction is DATA'
OLD_TAIL='eventual aligned local index m>=0; fixed endpoints over Q; finite correction is DATA'
IDENTITY='B_r - sum c*theta^d*S^k*A_j = E_r in Q(z); E_r is the printed polynomial residual.'
MINIMAL='Cutoffs are minimal for these printed residuals; no optimality over other operators is asserted.'
ACCOUNTING='Disjoint JSON value bytes: source + target + operator + boundary + other_payload = full_payload. Boundary includes residuals and boundary values. Do not add the total to its components.'
ENCODING='UTF-8 compact JSON; sorted keys; complete certificate includes this cost field'
INTERPRET={'causal':'The regular rational multiplier is exact for every local index n>=0; no finite correction is used.','full':'The source-only operator is exact for every local index n>=0; all residuals and cutoffs are zero.','tail':'The source-only operator is exact for lane m>=N. At earlier indices the printed DATA correction is required; it is not a source-only full-index construction.'}
INTEGER=re.compile(r'-?(0|[1-9][0-9]*)\Z')
RATIONAL=re.compile(r'-?(0|[1-9][0-9]*)(/[1-9][0-9]*)?\Z')
PINS={'check_tail.py':'11247b76b02d9f8457e39a01baf69117ea806f63d872943b6bb62bac5428fc38','full_checker.py':'d8c061c52f1725b351cd675e938d6f1b2e877e2c5b1c7a4d8f36fc2cfc27ed71'}

def require(condition,reason):
    if not condition:raise ValueError(reason)

def keys(obj,wanted):
    require(type(obj) is dict and obj.keys()==set(wanted),'unexpected object fields')

def number(n,maximum=2**53-1):
    return type(n) is int and 0<=n<=maximum

def compact(obj):
    return len(json.dumps(obj,ensure_ascii=False,sort_keys=True,separators=(',',':'),allow_nan=False).encode('utf-8'))

def frame(obj):
    nodes=0
    def visit(value,depth):
        nonlocal nodes
        nodes+=1
        require(nodes<=20000 and depth<=16,'certificate frame cap')
        if value is None:return
        if type(value) is str:require(len(value)<=4096,'certificate string cap');return
        if type(value) is int:require(abs(value)<=2**53-1,'safe integer metadata required');return
        require(type(value) in (dict,list),'plain JSON values required')
        if type(value) is dict:
            require(len(value)<=64 and all(type(k) is str and len(k)<=128 for k in value),'certificate key cap')
            children=value.values()
        else:
            require(len(value)<=1000,'certificate array cap');children=value
        for child in children:visit(child,depth+1)
    visit(obj,0)
    require(compact(obj)<=1048576,'certificate byte cap')

def rational(s):
    require(type(s) is str and len(s)<=2500 and RATIONAL.fullmatch(s),'rational syntax/cap')
    q=Fraction(s)
    require(max(q.numerator.bit_length(),q.denominator.bit_length())<=4096,'coefficient bit cap')
    require(str(q)==s,'noncanonical rational')
    return q

def polynomial(a,maximum=128):
    require(type(a) is list and 1<=len(a)<=maximum+1,'polynomial degree/arity cap')
    out=[rational(c) for c in a]
    while len(out)>1 and out[-1]==0:out.pop()
    return out

def endpoint(row,models):
    keys(row,('id','archive_id','offset','p','q'))
    i=row['archive_id']
    require(number(i,999999) and type(row['offset']) is int and abs(row['offset'])<=2**53-1,'endpoint ID/offset')
    require(row['id']=='SINS:A%06d'%i,'endpoint namespace')
    for a in (row['p'],row['q']):
        require(type(a) is list and 1<=len(a)<=17 and all(type(c) is str and INTEGER.fullmatch(c) and len(c.lstrip('-'))<=64 for c in a),'raw input syntax/degree/digit cap')
    require(int(row['q'][0])!=0,'nonregular raw endpoint')
    if models is not None:
        raw=models[i]
        require(row['offset']==raw['offset'] and row['p']==list(map(str,raw['p'])) and row['q']==list(map(str,raw['q'])),'raw archived binding')

def verify_costs(c):
    d=c['description_bytes']
    keys(d,('source','target','operator','boundary','other_payload','full_payload','encoding','accounting'))
    for key in ('source','target','operator','boundary','other_payload','full_payload'):require(number(d[key]),'integer cost metadata')
    parts={'source':compact(c['source']),'target':compact(c['target']),'operator':compact(c['causal'] if c['mode']=='causal' else c['operators']),'boundary':0 if c['mode']=='causal' else compact(c['residuals'])+compact(c['boundary'])}
    expected=dict(parts,other_payload=compact(c)-sum(parts.values()),full_payload=compact(c),encoding=ENCODING,accounting=ACCOUNTING)
    require(d==expected,'disjoint description byte accounting')

_REFERENCE=None

def reference_checker():
    modules={}
    for name in ('full_checker.py','check_tail.py'):
        pin=PINS[name]
        path=ROOT/'inputs/reference'/name
        require(hashlib.sha256(path.read_bytes()).hexdigest()==pin,'frozen checker hash')
        spec=importlib.util.spec_from_file_location('sbc01_reference_'+name[:-3],path)
        module=importlib.util.module_from_spec(spec)
        previous=sys.modules.get('full_checker')
        if name=='check_tail.py':sys.modules['full_checker']=modules['full_checker.py']
        try:spec.loader.exec_module(module)
        finally:
            if name=='check_tail.py':
                if previous is None:sys.modules.pop('full_checker',None)
                else:sys.modules['full_checker']=previous
        modules[name]=module
    return modules['check_tail.py']

def load_reference():
    global _REFERENCE
    if _REFERENCE is None:_REFERENCE=reference_checker()
    return _REFERENCE

def read_models(path):
    """Only this hash-checking loader creates authenticated archive bindings."""
    return load_reference().read_models(path)

def strict(c,models):
    frame(c)
    require(type(c) is dict and c.get('mode') in INTERPRET,'operator mode')
    mode=c['mode']
    common={'schema','record_id','author','mode','scope','source_identity','models_sha256','index_scope','source','target','basis','interpretation','description_bytes'}
    keys(c,common|({'causal'} if mode=='causal' else {'source_lanes','target_lanes','operators','residuals','boundary','identity'}))
    require(c['schema']=='SBC01-operator-v1' and c['author']=='Komorebi P.' and c['source_identity']=='CONDITIONAL' and c['models_sha256']==SHA and c['index_scope']==INDEX,'schema/author/source/index scope')
    require(c['scope']==(TAIL if mode=='tail' else FULL) and c['interpretation']==INTERPRET[mode],'mode scope/interpretation')
    endpoint(c['source'],models);endpoint(c['target'],models)
    k=d=e=0
    if mode=='causal':
        require(c['basis'] is None,'causal basis');keys(c['causal'],('numerator','denominator'))
        for a in c['causal'].values():
            polynomial(a)
            require(all(INTEGER.fullmatch(x) for x in a),'causal integer coefficients')
        require(int(c['causal']['denominator'][0])!=0,'causal nonregular denominator')
    else:
        require(c['identity']==IDENTITY,'packet identity interpretation')
        basis=c['basis'];keys(basis,('max_shift','max_degree','residual_degree','nonzero_distinct_operator_columns'))
        k,d,e=(basis[n] for n in ('max_shift','max_degree','residual_degree'))
        require(number(k,3) and number(d,3) and number(e,4) and number(basis['nonzero_distinct_operator_columns'],64),'basis cap')
        if mode=='full':require(e==0,'full residual basis')
        for packet in (c['source_lanes'],c['target_lanes']):
            keys(packet,('denominator','numerators'));den=polynomial(packet['denominator'])
            require(den[0]!=0 and type(packet['numerators']) is list and len(packet['numerators'])==4,'packet denominator/arity')
            require(4*(len(den)-1)<=128,'packet lift degree cap')
            for r,a in enumerate(packet['numerators']):require(4*(len(polynomial(a))-1)+r<=128,'packet lift degree cap')
        require(type(c['operators']) is list and len(c['operators'])==4 and type(c['residuals']) is list and len(c['residuals'])==4,'operator/residual arity')
        words=set();res=[]
        for terms,raw in zip(c['operators'],c['residuals']):
            v=polynomial(raw,e);require(list(map(str,v))==raw,'canonical residual degree')
            if mode=='full':require(v==[0],'full finite correction forbidden')
            res.append(v);require(type(terms) is list and len(terms)<=64,'operator term cap')
            for t in terms:
                keys(t,('source_lane','shift','degree','coefficient'))
                require(number(t['source_lane'],3) and number(t['shift'],k) and number(t['degree'],d),'operator word bounds')
                require(rational(t['coefficient'])!=0,'zero operator coefficient')
                words.add((t['source_lane'],t['shift'],t['degree']))
        require(len(words)<=basis['nonzero_distinct_operator_columns'],'operator column metadata')
        degrees=[-1 if v==[0] else len(v)-1 for v in res];thresholds=[v+1 for v in degrees];N=max(thresholds);L=max([4*v+r+1 for r,v in enumerate(degrees) if v>=0]+[0])
        b=c['boundary'];keys(b,('classification','lane_thresholds','lane_cutoff','safe_local_cutoff','minimal_local_cutoff','values','minimality'))
        require(b['classification']=='DATA; finite correction, not source-derived' and b['minimality']==MINIMAL,'DATA/minimality interpretation')
        require(type(b['lane_thresholds']) is list and len(b['lane_thresholds'])==4 and all(number(n) for n in b['lane_thresholds']) and b['lane_thresholds']==thresholds,'lane cutoffs')
        require(all(number(b[n]) for n in ('lane_cutoff','safe_local_cutoff','minimal_local_cutoff')) and (b['lane_cutoff'],b['safe_local_cutoff'],b['minimal_local_cutoff'])==(N,4*N,L),'printed cutoff')
        require(type(b['values']) is list and len(b['values'])==4 and all(type(v) is list and len(v)==N for v in b['values']),'boundary array arity')
        for row in b['values']:
            for value in row:rational(value)
    require(c['record_id']=='SBC01:operator:A%06d:A%06d:%s:k%d:d%d:e%d:v1'%(c['source']['archive_id'],c['target']['archive_id'],mode,k,d,e),'certificate ID/basis')
    verify_costs(c)

def integer_product(a,b,budget):
    require(len(a)+len(b)-2<=128,'causal polynomial degree cap')
    budget[0]+=len(a)*len(b);require(budget[0]<=3000000 and time.monotonic()<=budget[1],'causal operation/deadline cap')
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j]+=x*y;require(out[i+j].bit_length()<=4096,'causal coefficient bit cap')
    while len(out)>1 and out[-1]==0:out.pop()
    return out

def old_costs(view):
    parts={'source':compact(view['source']),'target':compact(view['target']),'operator':compact(view['operators']),'boundary':compact(view['residuals'])+compact(view['boundary'])}
    costs=dict(parts,other_payload=0,full_payload=0,encoding=ENCODING,accounting=ACCOUNTING);view['description_bytes']=costs
    for _ in range(16):
        total=compact(view);other=total-sum(parts.values())
        if costs['full_payload']==total and costs['other_payload']==other:return
        costs['full_payload']=total;costs['other_payload']=other
    raise ValueError('adapter cost fixed point')

def verify_certificate(c,models=None,reference=None):
    try:
        strict(c,models)
        mode=c['mode']
        if mode=='causal':
            source,target=c['source'],c['target'];budget=[0,time.monotonic()+8]
            ints=lambda a:list(map(int,a))
            product=lambda a,b:integer_product(a,b,budget)
            left=product(product(ints(c['causal']['numerator']),ints(source['p'])),ints(target['q']))
            right=product(product(ints(c['causal']['denominator']),ints(target['p'])),ints(source['q']))
            require(left==right,'causal polynomial cross-product')
            reference=reference or load_reference()
            archived=isinstance(models,reference.PinnedModels)
            return {'valid':True,'mode':mode,'exactIdentities':1,'rawBoundaryChecks':0,'bindingsChecked':models is not None,'archived_bindings':archived}
        reference=reference or load_reference()
        wanted=('author','source_identity','models_sha256','index_scope','source','target','basis','source_lanes','target_lanes','operators','residuals','boundary','identity')
        view=copy.deepcopy({k:c[k] for k in wanted})
        view.update(schema='SUT01-tail-operator-v1',scope=OLD_TAIL,interpretation=INTERPRET['tail'],record_id='SUT01:tail:A%06d:A%06d:k%d:d%d:e%d:v1'%(c['source']['archive_id'],c['target']['archive_id'],c['basis']['max_shift'],c['basis']['max_degree'],c['basis']['residual_degree']))
        old_costs(view)
        checked=reference.verify(view,models)
        require(checked['status']=='PASS','frozen checker rejection')
        return {'valid':True,'mode':mode,'exactIdentities':checked['exact_residual_identities'],'rawBoundaryChecks':checked['raw_boundary_values_checked'],'bindingsChecked':checked['model_bindings_checked'],'archived_bindings':checked['archived_bindings']}
    except (ValueError,TypeError,KeyError,IndexError,ArithmeticError,RecursionError) as error:
        return {'valid':False,'reason':str(error)}

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate',type=Path);parser.add_argument('--models',type=Path)
    args=parser.parse_args()
    try:
        require(args.certificate.stat().st_size<=1048576,'certificate file byte cap')
        c=json.loads(args.certificate.read_bytes());reference=load_reference()
        models=reference.read_models(args.models) if args.models else None
        out=verify_certificate(c,models,reference)
    except (OSError,ValueError,TypeError,KeyError,ArithmeticError) as error:out={'valid':False,'reason':str(error)}
    print(json.dumps(out,sort_keys=True))
    if not out['valid']:raise SystemExit(1)

if __name__=='__main__':main()
