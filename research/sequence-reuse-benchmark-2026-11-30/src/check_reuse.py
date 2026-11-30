"""SRB-01 independent exact decoder/cost checker. Komorebi P.

Standard library only. No encoder, selection code or producer arithmetic import.
An expected archive is audit truth only and is never used to recover an output.
"""
from __future__ import annotations
import copy
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path, PurePosixPath
import re

DATASET_SHA='6ddf5cced9392db4fcda6f550727dff113cb94fbd7d84fdc926dce00319fd7a8'
INDEX='Aligned local indices n>=0 over Q; archived offsets retained as metadata; source identities CONDITIONAL.'
LIMITS={'input_degree':16,'input_digits':64,'polynomial_degree':64,'coefficient_bits':8192,'tasks':512}
SUPPORT={'literal':['src/literal_codec.py','data/literal-proof.md'],'bank':['src/reuse_codec.py','src/check_reuse.py','PROOFS_CODEC.md']}
INTEGER=re.compile(r'-?(0|[1-9][0-9]*)\Z')
RATIONAL=re.compile(r'-?(0|[1-9][0-9]*)(/[1-9][0-9]*)?\Z')
MODEL_ID=re.compile(r'A[0-9]{6}\Z')
HEX=re.compile(r'[0-9a-f]{64}\Z')

class ResourceLimit(ValueError):pass

def require(test,reason):
    if not test:raise ValueError(reason)

def cap(test,reason):
    if not test:raise ResourceLimit('resource cap: '+reason)

def keys(obj,wanted):
    require(type(obj) is dict and obj.keys()==set(wanted),'unexpected codec fields')

def integer(value,minimum=0,maximum=2**53-1):
    return type(value) is int and minimum<=value<=maximum

def canonical(obj):
    """Compact UTF8 JSON with sorted ASCII keys and no implicit conversions."""
    nodes=0
    def visit(value,depth):
        nonlocal nodes
        nodes+=1;cap(nodes<=100000 and depth<=20,'JSON nodes/depth')
        if value is None or type(value) in (str,bool):return
        if type(value) is int:
            require(abs(value)<=2**53-1,'unsafe JSON integer');return
        require(type(value) in (dict,list),'non-JSON codec value')
        if type(value) is dict:
            require(all(type(k) is str and k.isascii() for k in value),'ASCII object keys required')
            children=value.values()
        else:children=value
        for child in children:visit(child,depth+1)
    visit(obj,0)
    out=json.dumps(obj,sort_keys=True,separators=(',',':'),ensure_ascii=False,allow_nan=False).encode('utf-8')
    cap(len(out)<=33554432,'JSON bytes')
    return out

def digest(value):
    return hashlib.sha256(value).hexdigest()

def coefficient(value):
    if type(value) is F:out=value
    elif type(value) is int:out=F(value)
    elif type(value) is str:
        cap(len(value)<=5000,'rational wire length')
        require(RATIONAL.fullmatch(value),'rational syntax')
        out=F(value);require(str(out)==value,'noncanonical rational coefficient')
    else:raise ValueError('exact rational coefficient required')
    cap(max(out.numerator.bit_length(),out.denominator.bit_length())<=8192,'rational bits')
    return out

def trim(a):
    out=[coefficient(x) for x in a]
    while len(out)>1 and out[-1]==0:out.pop()
    out=out or [F(0)];cap(len(out)-1<=64,'polynomial degree')
    return out

def parse_poly(a):
    require(type(a) in (list,tuple) and len(a)>0,'nonempty polynomial required')
    cap(len(a)<=65,'polynomial coefficient count')
    return trim(a)

def add(a,b):
    return trim([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))])

def scale(a,c):
    c=coefficient(c)
    return trim([x*c for x in a])

def multiply(a,b):
    cap(len(a)+len(b)-2<=64,'polynomial product degree')
    out=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]=coefficient(out[i+j]+x*y)
    return trim(out)

def divrem(a,b):
    a=trim(a);b=trim(b);require(b!=[0],'zero polynomial divisor')
    q=[F(0)]*max(1,len(a)-len(b)+1)
    while a!=[0] and len(a)>=len(b):
        j=len(a)-len(b);v=coefficient(a[-1]/b[-1]);q[j]+=v
        a=add(a,[F(0)]*j+[-v*x for x in b])
    return trim(q),a

def exact_div(a,b):
    q,r=divrem(a,b);require(r==[0],'nonexact polynomial division');return q

def canonical_rational(p,q):
    """C(P/Q): monic gcd cancellation, then denominator constant one."""
    p=parse_poly(p);q=parse_poly(q);require(q[0]!=0,'nonregular rational denominator')
    if p==[0]:return [F(0)],[F(1)]
    a,b=p,q
    while b!=[0]:a,b=b,divrem(a,b)[1]
    g=scale(a,1/a[-1]);p=exact_div(p,g);q=exact_div(q,g)
    unit=1/q[0]
    return scale(p,unit),scale(q,unit)

def validate_model(model,key=None):
    keys(model,('id','offset','p','q'))
    require(type(model['id']) is str and MODEL_ID.fullmatch(model['id']),'model ID')
    if key is not None:require(model['id']==key,'dictionary/model ID mismatch')
    require(integer(model['offset'],-(2**53-1)),'integer model offset')
    for a in (model['p'],model['q']):
        require(type(a) is list and len(a)>0,'nonempty raw integer arrays required')
        cap(len(a)<=17,'raw degree16')
        for value in a:
            require(type(value) is str and INTEGER.fullmatch(value),'raw integer syntax')
            cap(len(value.lstrip('-'))<=64,'raw coefficient digits64')
            require(str(int(value))==value,'canonical raw integer string')
    require(int(model['q'][0])!=0,'nonregular raw denominator')
    return model

def model_sha(model):
    validate_model(model)
    return digest(canonical(model))

def frozen_bank():
    return {'SRB01:G:%s:k%d'%(('m' if c<0 else 'p')+str(abs(c)),k):{'id':'SRB01:G:%s:k%d'%(('m' if c<0 else 'p')+str(abs(c)),k),'gain':str(c),'shift':k} for c in (-2,-1,1,2) for k in (1,2)}

def validate_operator(op):
    keys(op,('id','gain','shift'))
    require(type(op['id']) is str and op['id'] in frozen_bank(),'frozen operator ID')
    require(type(op['gain']) is str and type(op['shift']) is int and op==frozen_bank()[op['id']],'frozen gain/shift descriptor')
    return op

def apply_word(source,op):
    validate_model(source);validate_operator(op)
    p=parse_poly(source['p']);q=parse_poly(source['q'])
    for _ in range(op['shift']):
        initial=coefficient(p[0]/q[0])
        numerator=add(p,scale(q,-initial))
        require(numerator[0]==0,'forward-shift boundary subtraction')
        p=trim(numerator[1:])
    return canonical_rational(scale(p,int(op['gain'])),q)

def verify_word(source,target,op):
    """True/False exact word membership; malformed/capped data raises ValueError."""
    validate_model(target)
    p,q=apply_word(source,op)
    return multiply(p,parse_poly(target['q']))==multiply(parse_poly(target['p']),q)

check_word=verify_word

def _model_map(models,expected=None):
    require(type(models) is dict,'model dictionary required');cap(len(models)<=512,'source dictionary size')
    for name,model in models.items():
        require(type(name) is str and MODEL_ID.fullmatch(name),'source dictionary key')
        validate_model(model,name)
        if expected is not None:
            require(name in expected,'source missing from audit archive')
            validate_model(expected[name],name)
            require(canonical(model)==canonical(expected[name]),'raw source audit binding')

def _support(bundle,root):
    support=bundle['support'];wanted=SUPPORT[bundle['profile']]
    require(type(support) is list and len(support)==len(wanted),'support list length')
    for row,path in zip(support,wanted):
        keys(row,('path','sha256','bytes'))
        require(row['path']==path and type(row['sha256']) is str and HEX.fullmatch(row['sha256']) and integer(row['bytes']),'support descriptor/order')
        if root is not None:
            base=Path(root).resolve();file=base.joinpath(*PurePosixPath(path).parts)
            require(file.resolve().is_relative_to(base) and file.is_file() and not file.is_symlink(),'support file missing/linked/outside root')
            raw=file.read_bytes()
            require(len(raw)==row['bytes'] and digest(raw)==row['sha256'],'support raw bytes/hash mismatch: '+path)
    return sum(row['bytes'] for row in support)

def _header(bundle,common,expected,root):
    keys(bundle,('schema','author','profile','dataset_sha256','index_scope','support','tasks','sources','bank','targets'))
    require(bundle['schema']=='SRB01-bundle-v1' and bundle['author']=='Komorebi P.' and bundle['profile'] in ('literal','bank') and bundle['dataset_sha256']==DATASET_SHA and bundle['index_scope']==INDEX,'codec schema/profile/domain')
    canonical(bundle);_model_map(common,expected);_model_map(bundle['sources'],expected)
    require(not (common.keys()&bundle['sources'].keys()),'duplicate common/local source IDs')
    if bundle['profile']=='literal':require(bundle['sources']=={} and bundle['bank']=={},'literal profile source/bank payload')
    else:
        require(type(bundle['bank']) is dict and bundle['bank'].keys()==frozen_bank().keys(),'all eight frozen words required')
        for name,op in bundle['bank'].items():validate_operator(op);require(op['id']==name,'bank key/ID')
    tasks=bundle['tasks'];require(type(tasks) is list,'task list required');cap(len(tasks)<=512,'task count')
    seen=set();sources=set();targets=set();allowed={}
    for task in tasks:
        keys(task,('id','source','target'))
        require(type(task['id']) is str and 0<len(task['id'])<=128 and task['id'] not in seen,'task ID/order record');seen.add(task['id'])
        for field in ('source','target'):require(type(task[field]) is str and MODEL_ID.fullmatch(task[field]),'task endpoint ID')
        sources.add(task['source']);targets.add(task['target']);allowed.setdefault(task['target'],set()).add(task['source'])
        if expected is not None:
            require(task['source'] in expected and task['target'] in expected,'task audit endpoint missing')
    require(type(bundle['targets']) is dict and bundle['targets'].keys()==targets,'target pool differs from tasks')
    require(bundle['sources'].keys()<=sources,'local source is not a declared task input')
    support_bytes=_support(bundle,root)
    return allowed,support_bytes

def decode_bundle(bundle,common=None,expected_models=None,root=None):
    """Decode using explicit dictionaries only; expected_models is audit-only."""
    common={} if common is None else common
    allowed,_=_header(bundle,common,expected_models,root)
    available=dict(common);available.update(bundle['sources']);decoded={}
    for name,entry in bundle['targets'].items():
        require(type(name) is str and MODEL_ID.fullmatch(name),'target dictionary ID')
        require(type(entry) is dict and entry.get('kind') in ('literal','source','advance'),'target entry kind')
        kind=entry['kind']
        if kind=='literal':
            keys(entry,('kind','sha256','model'));validate_model(entry['model'],name);model=copy.deepcopy(entry['model'])
        elif kind=='source':
            keys(entry,('kind','sha256','source'));require(entry['source']==name and name in available,'source reference unavailable or alias renamed');model=copy.deepcopy(available[name])
        else:
            keys(entry,('kind','sha256','source','operator','offset','p_length','q_length','restorer'))
            require(bundle['profile']=='bank','advance in literal profile')
            require(type(entry['source']) is str and entry['source'] in available and entry['source'] in allowed[name],'advance source not explicit task input')
            require(type(entry['operator']) is str and entry['operator'] in bundle['bank'],'advance operator lookup')
            require(integer(entry['offset'],-(2**53-1)) and integer(entry['p_length'],1,17) and integer(entry['q_length'],1,17),'restoration offset/length types')
            require(type(entry['restorer']) is list and len(entry['restorer'])>0,'restorer polynomial required')
            h=parse_poly(entry['restorer']);require(list(map(str,h))==entry['restorer'] and h[0]!=0,'canonical regular restorer required')
            pc,qc=apply_word(available[entry['source']],bundle['bank'][entry['operator']])
            p=multiply(h,pc);q=multiply(h,qc)
            require(all(x.denominator==1 for x in p+q),'restoration is not integral')
            require(len(p)<=entry['p_length'] and len(q)<=entry['q_length'],'restoration truncation forbidden')
            p=[str(x.numerator) for x in p]+['0']*(entry['p_length']-len(p));q=[str(x.numerator) for x in q]+['0']*(entry['q_length']-len(q))
            model={'id':name,'offset':entry['offset'],'p':p,'q':q};validate_model(model,name)
        require(type(entry['sha256']) is str and HEX.fullmatch(entry['sha256']) and model_sha(model)==entry['sha256'],'target literal-presentation digest mismatch')
        if expected_models is not None:
            require(name in expected_models,'target missing from audit archive');validate_model(expected_models[name],name)
            require(canonical(model)==canonical(expected_models[name]),'decoded raw target audit binding')
        decoded[name]=model
    return [copy.deepcopy(decoded[task['target']]) for task in bundle['tasks']]

def costs(bundle,common=None,root=None):
    """Complete logical cost; support_authenticated is false without root."""
    common={} if common is None else common
    decode_bundle(bundle,common,root=root)
    parts={key:len(canonical(bundle[key])) for key in ('sources','bank','targets','tasks')}
    total=len(canonical(bundle));parts['other_envelope']=total-sum(parts.values())
    require(parts['other_envelope']>=0,'negative enclosing envelope')
    support=_support(bundle,root);common_bytes=len(canonical(common)) if common else 0
    return dict(parts,bundle_bytes=total,support_bytes=support,common_input_bytes=common_bytes,
        complete_logical_bytes=total+support+common_bytes,support_authenticated=root is not None)
