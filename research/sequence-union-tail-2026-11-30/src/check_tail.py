"""Independent SUT-01 checker: Python standard library + frozen Fraction kernel.

No SymPy and no producer import. Acceptance checks a rational identity and
independently recomputes every displayed boundary value from raw P/Q recurrence.
"""
import argparse,gzip,hashlib,json,re
from fractions import Fraction as F
from pathlib import Path
import full_checker as f

MODEL_SHA='6ddf5cced9392db4fcda6f550727dff113cb94fbd7d84fdc926dce00319fd7a8'
SCHEMA='SUT01-tail-operator-v1'
SCOPE='eventual aligned local index m>=0; fixed endpoints over Q; finite correction is DATA'
ACCOUNTING='Disjoint JSON value bytes: source + target + operator + boundary + other_payload = full_payload. Boundary includes residuals and boundary values. Do not add the total to its components.'
class PinnedModels(dict):pass
def read_models(path):
    raw=Path(path).read_bytes()
    if hashlib.sha256(raw).hexdigest()!=MODEL_SHA:raise ValueError('model archive hash')
    return PinnedModels((r['id'],r) for r in map(json.loads,gzip.decompress(raw).splitlines()))
def compact(o):return len(json.dumps(o,separators=(',',':'),sort_keys=True,ensure_ascii=False).encode('utf-8'))
def exact_div(a,b):
    a=f.trim(a);b=f.trim(b)
    if b==[0]:raise ValueError('zero polynomial divisor')
    out=[F(0)]*max(1,len(a)-len(b)+1)
    while a!=[0] and len(a)>=len(b):
        k=len(a)-len(b);c=a[-1]/b[-1];out[k]+=c;a=f.add(a,[F(0)]*k+[-c*v for v in b])
    if a!=[0]:raise ValueError('nonexact denominator quotient')
    return f.trim(out)
def raw_endpoint(row,models):
    i=row['archive_id']
    if type(i) is not int or not 0<=i<1000000 or row['id']!='SINS:A%06d'%i or type(row['offset']) is not int:raise ValueError('endpoint namespace/offset')
    for a in [row['p'],row['q']]:
        if not isinstance(a,list) or not 1<=len(a)<=33 or any(not isinstance(c,str) or len(c.lstrip('-'))>256 or not re.fullmatch(r'-?(0|[1-9][0-9]*)',c) for c in a):raise ValueError('raw integer input cap/syntax')
    p,q=f.parse(row['p']),f.parse(row['q'])
    if q[0]==0:raise ValueError('nonregular input')
    if models is not None:
        raw=models[i]
        if row['offset']!=raw['offset'] or row['p']!=list(map(str,raw['p'])) or row['q']!=list(map(str,raw['q'])):raise ValueError('model binding')
    return p,q
def coefficients(p,q,count):
    out=[]
    for n in range(count):
        value=((p[n] if n<len(p) else F(0))-sum(q[j]*out[n-j] for j in range(1,min(n,len(q)-1)+1)))/q[0]
        out.append(value)
        # Keep internal zeros: these are sequence arrays, not polynomials.
        f.trim([value])
    return out
def verify_costs(c):
    d=c['description_bytes'];parts=dict(source=compact(c['source']),target=compact(c['target']),operator=compact(c['operators']),boundary=compact(c['residuals'])+compact(c['boundary']))
    expected=dict(**parts,other_payload=compact(c)-sum(parts.values()),full_payload=compact(c),encoding='UTF-8 compact JSON; sorted keys; complete certificate includes this cost field',accounting=ACCOUNTING)
    if d!=expected:raise ValueError('description byte accounting')
    return expected
def verify(cert,models=None):
    if cert['schema']!=SCHEMA or cert['scope']!=SCOPE or cert['source_identity']!='CONDITIONAL' or cert['author']!='Komorebi P.' or cert['models_sha256']!=MODEL_SHA:raise ValueError('schema/scope/source binding')
    if cert['index_scope']!='Aligned local index; original offsets are metadata, not absolute-index shifts.':raise ValueError('index scope')
    if cert['identity']!='B_r - sum c*theta^d*S^k*A_j = E_r in Q(z); E_r is the printed polynomial residual.' or cert['interpretation']!='The source-only operator is exact for lane m>=N. At earlier indices the printed DATA correction is required; it is not a source-only full-index construction.':raise ValueError('identity interpretation')
    basis=cert['basis'];kmax,dmax,emax=[basis[k] for k in ['max_shift','max_degree','residual_degree']]
    if any(type(v) is not int for v in [kmax,dmax,emax]) or not(0<=kmax<=3 and 0<=dmax<=3 and 0<=emax<=8):raise ValueError('basis cap')
    count=basis['nonzero_distinct_operator_columns']
    if type(count) is not int or not 0<=count<=64:raise ValueError('column cap')
    sid,tid=cert['source']['archive_id'],cert['target']['archive_id']
    expected='SUT01:tail:A%06d:A%06d:k%d:d%d:e%d:v1'%(sid,tid,kmax,dmax,emax)
    if cert['record_id']!=expected:raise ValueError('certificate ID')
    ps,qs=raw_endpoint(cert['source'],models);pt,qt=raw_endpoint(cert['target'],models)
    aa=f.lanes(cert['source'],cert['source_lanes']);bb=f.lanes(cert['target'],cert['target_lanes'])
    if not isinstance(cert['operators'],list) or len(cert['operators'])!=4 or not isinstance(cert['residuals'],list) or len(cert['residuals'])!=4:raise ValueError('lane arity')
    residuals=[];word_set=set();max_lookahead=-1
    for r,(target,terms,raw_residual) in enumerate(zip(bb,cert['operators'],cert['residuals'])):
        if not isinstance(raw_residual,list) or not 1<=len(raw_residual)<=emax+1:raise ValueError('residual degree cap')
        residual=f.parse(raw_residual)
        if list(map(str,residual))!=raw_residual:raise ValueError('canonical residual required')
        if not isinstance(terms,list) or len(terms)>64:raise ValueError('term cap')
        derived=[]
        for term in terms:
            j,k,d=[term[t] for t in ['source_lane','shift','degree']]
            if any(type(v) is not int for v in [j,k,d]) or not(0<=j<4 and 0<=k<=kmax and 0<=d<=dmax):raise ValueError('operator grammar/cap')
            coefficient=f.parse([term['coefficient']])[0]
            if coefficient==0:raise ValueError('zero operator term')
            v=aa[j]
            for _ in range(k):v=f.shifted(v)
            for _ in range(d):v=f.theta(v)
            derived.append((coefficient,v));word_set.add((j,k,d));max_lookahead=max(max_lookahead,k)
        # A deterministic product of distinct independently derived denominators
        # is deliberately independent of the producer matrix denominator.
        den=[F(1)]
        for q in sorted({tuple(target[1])}|{tuple(v[1]) for _,v in derived}):den=f.mul(den,list(q))
        total=f.mul(residual,den)
        for coefficient,v in derived:total=f.add(total,[coefficient*t for t in f.mul(v[0],exact_div(den,v[1]))])
        if total!=f.mul(target[0],exact_div(den,target[1])):raise ValueError('exact residual identity')
        residuals.append(residual)
    if len(word_set)>count:raise ValueError('operator column metadata')
    degrees=[-1 if e==[0] else len(e)-1 for e in residuals];thresholds=[d+1 for d in degrees];n=max(thresholds)
    minimum=max([4*d+r+1 for r,d in enumerate(degrees) if d>=0]+[0]);boundary=cert['boundary']
    if boundary['classification']!='DATA; finite correction, not source-derived' or boundary['minimality']!='Cutoffs are minimal for these printed residuals; no optimality over other operators is asserted.':raise ValueError('boundary interpretation')
    if any(type(boundary[k]) is not int for k in ['lane_cutoff','safe_local_cutoff','minimal_local_cutoff']) or not isinstance(boundary['lane_thresholds'],list) or any(type(v) is not int for v in boundary['lane_thresholds']):raise ValueError('integer cutoffs required')
    if boundary['lane_thresholds']!=thresholds or boundary['lane_cutoff']!=n or boundary['safe_local_cutoff']!=4*n or boundary['minimal_local_cutoff']!=minimum:raise ValueError('forged cutoff')
    values=boundary['values']
    if not isinstance(values,list) or len(values)!=4 or any(not isinstance(v,list) or len(v)!=n for v in values):raise ValueError('boundary arity')
    parsed=[]
    for v in values:
        parsed.append([f.parse([c])[0] for c in v])
    # Independent raw recurrence, not the extracted packets or GF shift code.
    a=coefficients(ps,qs,4*(n+max(0,max_lookahead))+4) if n else []
    b=coefficients(pt,qt,4*n) if n else []
    boundary_checks=0
    for r,terms in enumerate(cert['operators']):
        for m in range(n):
            observed=b[4*m+r]-sum(F(t['coefficient'])*m**t['degree']*a[4*(m+t['shift'])+t['source_lane']] for t in terms)
            expected=residuals[r][m] if m<len(residuals[r]) else F(0)
            if observed!=expected or parsed[r][m]!=expected:raise ValueError('raw boundary recurrence')
            boundary_checks+=1
    byte_costs=verify_costs(cert)
    return dict(status='PASS',record_id=cert['record_id'],exact_lane_extractions=2,exact_residual_identities=4,raw_boundary_values_checked=boundary_checks,
                lane_cutoff=n,safe_local_cutoff=4*n,minimal_local_cutoff=minimum,cutoff_minimal_for_printed_residuals=True,
                model_bindings_checked=models is not None,archived_bindings=isinstance(models,PinnedModels),source_identity='CONDITIONAL',description_bytes=byte_costs,
                method='Standard-library Fraction rational identities plus raw P/Q coefficient recurrence; no synthesis solver',
                interpretation='Exact tail operator; all-index correction requires the charged finite DATA. No source-only full-index claim.')

def main():
    ap=argparse.ArgumentParser();ap.add_argument('certificate',type=Path);ap.add_argument('--models',type=Path);a=ap.parse_args()
    obj=json.loads(a.certificate.read_bytes());models=read_models(a.models) if a.models else None
    print(json.dumps(verify(obj.get('certificate',obj),models)))
if __name__=='__main__':main()
