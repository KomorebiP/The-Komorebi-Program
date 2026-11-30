"""SOV-01 independent certificate checker: Fraction polynomials only, no SymPy."""
from fractions import Fraction as F
import argparse,hashlib,json,re
from pathlib import Path
def trim(a):
    a=list(a)
    if any(max(t.numerator.bit_length(),t.denominator.bit_length())>32768 for t in a):raise ValueError('checker coefficient resource cap')
    while len(a)>1 and a[-1]==0:a.pop()
    return a or [F(0)]
def add(a,b):return trim([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))])
def neg(a):return trim([-c for c in a])
def mul(a,b):
    if len(a)+len(b)>8194:raise ValueError('checker polynomial resource cap')
    c=[F(0)]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):c[i+j]+=u*v
    if any(max(t.numerator.bit_length(),t.denominator.bit_length())>32768 for t in c):raise ValueError('checker coefficient resource cap')
    return trim(c)
def derivative(a):return trim([i*a[i] for i in range(1,len(a))])
def parse(a):
    if not isinstance(a,list) or not 1<=len(a)<=513:raise ValueError('coefficient count cap')
    if any(not isinstance(c,str) or len(c)>4096 or not re.fullmatch(r'-?(0|[1-9][0-9]*)(/[1-9][0-9]*)?',c) for c in a):raise ValueError('coefficient syntax/cap')
    return trim([F(c) for c in a])
def ratio(p,q):
    if q[0]==0:raise ValueError('nonregular denominator')
    p,q=trim(p),trim(q)
    def div(a,b):
        a=a.copy();out=[F(0)]*max(1,len(a)-len(b)+1)
        while a!=[0] and len(a)>=len(b):
            k=len(a)-len(b);c=a[-1]/b[-1];out[k]+=c;a=add(a,[F(0)]*k+[-c*v for v in b])
        return trim(out),a
    a,b=p,q
    while b!=[0]:a,b=b,div(a,b)[1]
    p,q=div(p,a)[0],div(q,a)[0];scale=q[0]
    return (trim([c/scale for c in p]),trim([c/scale for c in q]))
def plus(a,b):return ratio(add(mul(a[0],b[1]),mul(b[0],a[1])),mul(a[1],b[1]))
def shifted(a):
    p,q=a;c=p[0]/q[0];num=add(p,[-c*v for v in q]);assert num[0]==0
    return ratio(trim(num[1:]),q)
def theta(a):
    p,q=a;num=add(mul(derivative(p),q),neg(mul(p,derivative(q))));return ratio([F(0)]+num,mul(q,q))
def equal(a,b):return mul(a[0],b[1])==mul(b[0],a[1])
def lanes(endpoint,packet):
    p,q=parse(endpoint['p']),parse(endpoint['q']);d=parse(packet['denominator']);us=[parse(u) for u in packet['numerators']]
    if len(us)!=4 or q[0]==0 or d[0]==0:raise ValueError('lane arity or unit guard')
    lift=lambda a:trim([a[i//4] if i%4==0 else F(0) for i in range(4*len(a)-3)])
    inter=[F(0)]*max(1,max(4*(len(u)-1)+r+1 for r,u in enumerate(us)))
    for r,u in enumerate(us):
        for k,c in enumerate(u):inter[4*k+r]+=c
    if mul(q,trim(inter))!=mul(p,lift(d)):raise ValueError('lane extraction cross-product')
    return [ratio(u,d) for u in us]
def verify(cert,models=None):
    if cert['schema']!='SOV01-four-lane-operator-v1' or cert['scope']!='full aligned local index n>=0; fixed endpoints over Q' or cert['source_identity']!='CONDITIONAL':raise ValueError('schema/scope')
    if cert['models_sha256']!='6ddf5cced9392db4fcda6f550727dff113cb94fbd7d84fdc926dce00319fd7a8':raise ValueError('model cohort')
    for end in ['source','target']:
        row=cert[end]
        if row['id']!='SINS:A%06d'%row['archive_id']:raise ValueError('namespace')
        if models is not None:
            raw=models[row['archive_id']]
            if row['offset']!=raw['offset'] or row['p']!=list(map(str,raw['p'])) or row['q']!=list(map(str,raw['q'])):raise ValueError('archived endpoint binding')
    if cert['record_id']!='SOV01:operator:A%06d:A%06d:v1'%(cert['source']['archive_id'],cert['target']['archive_id']):raise ValueError('certificate identity')
    aa=lanes(cert['source'],cert['source_lanes']);bb=lanes(cert['target'],cert['target_lanes'])
    if len(cert['operators'])!=4:raise ValueError('target arity')
    checks=0
    for target,terms in zip(bb,cert['operators']):
        if len(terms)>64:raise ValueError('term cap')
        # Sum against a product of distinct term denominators, avoiding the
        # producer's chosen common denominator and linear system entirely.
        derived=[]
        for term in terms:
            j,k,d=(term[t] for t in ['source_lane','shift','degree'])
            if any(type(v)!=int for v in [j,k,d]) or not(0<=j<4 and 0<=k<=3 and 0<=d<=3):raise ValueError('operator grammar/cap')
            if k>cert['basis']['max_shift'] or d>cert['basis']['max_degree']:raise ValueError('declared basis')
            c=parse([term['coefficient']])[0];v=aa[j]
            for _ in range(k):v=shifted(v)
            for _ in range(d):v=theta(v)
            derived.append((c,v))
        dens={tuple(target[1])}
        dens.update(tuple(v[1]) for _,v in derived);den=[F(1)]
        for q in dens:den=mul(den,q)
        # Polynomial exact long division is independent of the synthesis solver.
        def quotient(a,b):
            a=a.copy();out=[F(0)]*max(1,len(a)-len(b)+1)
            while a!=[0] and len(a)>=len(b):
                k=len(a)-len(b);c=a[-1]/b[-1];out[k]+=c
                a=add(a,[F(0)]*k+[-c*v for v in b])
            if a!=[0]:raise ValueError('internal nonexact denominator quotient')
            return trim(out)
        total=[F(0)]
        for c,v in derived:total=add(total,[c*t for t in mul(v[0],quotient(den,v[1]))])
        if total!=mul(target[0],quotient(den,target[1])):raise ValueError('operator identity')
        checks+=1
    return dict(status='PASS',record_id=cert['record_id'],exact_lane_extractions=2,exact_operator_identities=checks,archived_bindings=models is not None,method='standard-library Fraction polynomial cross-products; no synthesis solver')
def main():
    ap=argparse.ArgumentParser();ap.add_argument('certificate',type=Path);a=ap.parse_args();obj=json.loads(a.certificate.read_bytes());print(json.dumps(verify(obj.get('certificate',obj))))
if __name__=='__main__':main()
