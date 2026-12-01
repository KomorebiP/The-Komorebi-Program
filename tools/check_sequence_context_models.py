"""Independent exact phase-polynomial certificates. Komorebi P.

This checker imports neither the producer's support rules nor its evaluator.
It proves source-expression membership by exact algebra on every residue,
then verifies the prescribed denominator and the required initial values.
"""
from fractions import Fraction as Q
from math import comb,factorial,isqrt
import hashlib,json

class InvalidCertificate(ValueError):pass

def poly(values):
    p=tuple(map(Q,values))
    while len(p)>1 and not p[-1]:p=p[:-1]
    if len(p)>11 or any(max(abs(x.numerator).bit_length(),x.denominator.bit_length())>8192 for x in p):raise InvalidCertificate('phase polynomial resource cap')
    return p
def add(a,b):return poly([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))])
def multiply(a,b):
    values=[Q(0)]*(len(a)+len(b)-1)
    for i in range(len(a)):
        for j in range(len(b)):values[i+j]+=a[i]*b[j]
    return poly(values)
def clean(data):return {c:poly(p) for c,p in data.items() if any(p)}
def plus(a,b):
    out=dict(a)
    for c,p in b.items():out[c]=add(out.get(c,(Q(0),)),p)
    return clean(out)
def times(a,b):
    out={}
    for c,p in a.items():
        for d,q in b.items():out[c*d]=add(out.get(c*d,(Q(0),)),multiply(p,q))
    if len(out)>64:raise InvalidCertificate('phase rate count cap')
    return clean(out)
def scalar(e):
    e=clean(e)
    if not e:return Q(0)
    if set(e)=={1} and len(e[1])==1:return e[1][0]
    raise InvalidCertificate('phase constant required')
def single_poly(e):
    e=clean(e)
    if not e:return (Q(0),)
    if set(e)!={1}:raise InvalidCertificate('phase polynomial required')
    return e[1]
def integer(x):
    if x.denominator!=1:raise InvalidCertificate('integer phase value required')
    return x.numerator

def phase_expression(tree,first,residue,period):
    visits=0
    def ev(t,depth=0):
        nonlocal visits
        visits+=1
        if visits>4096 or depth>256:raise InvalidCertificate('phase tree resource cap')
        op=t[0]
        if op=='const':return clean({1:poly([Q(t[1],t[2])])})
        if op=='n':return {1:poly([first+residue,period])}
        if op=='neg':return {c:poly([-x for x in p]) for c,p in ev(t[1],depth+1).items()}
        if op=='call':
            args=[ev(x,depth+1) for x in t[2:]];fn=t[1]
            if fn in ('floor','ceil'):
                p=single_poly(args[0])
                if any(x.denominator!=1 for x in p[1:]):raise InvalidCertificate('fractional nonconstant phase coefficient')
                value=p[0].numerator//p[0].denominator if fn=='floor' else -((-p[0].numerator)//p[0].denominator)
                return clean({1:poly([value,*p[1:]])})
            if fn=='binomial':
                p=single_poly(args[0]);k=integer(scalar(args[1]))
                if len(p)==1:
                    a=integer(p[0])
                    if not 0<=a<=4096:raise InvalidCertificate('constant binomial cap')
                    return clean({1:poly([comb(a,k) if 0<=k<=a else 0])})
                if len(p)>2 or any(x.denominator!=1 for x in p) or p[0]<0 or len(p)>1 and p[1]<0 or not 0<=k<=10:raise InvalidCertificate('binomial phase domain guard')
                out=(Q(1),)
                for j in range(k):out=multiply(out,add(p,(-j,)))
                return clean({1:poly([x/factorial(k) for x in out])})
            value=scalar(args[0])
            if fn=='sqrt':
                if value<0:raise InvalidCertificate('negative real square root')
                a,b=isqrt(value.numerator),isqrt(value.denominator)
                if a*a!=value.numerator or b*b!=value.denominator:raise InvalidCertificate('nonrational phase root')
                value=Q(a,b)
            elif fn=='factorial':
                k=integer(value)
                if not 0<=k<=256:raise InvalidCertificate('factorial phase cap')
                value=Q(factorial(k))
            elif fn=='fib':
                k=integer(value)
                if not 0<=k<=4096:raise InvalidCertificate('Fibonacci phase cap')
                a,b=0,1
                for _ in range(k):a,b=b,a+b
                value=Q(a)
            else:raise InvalidCertificate('unsupported phase function')
            return clean({1:poly([value])})
        a,b=ev(t[1],depth+1),ev(t[2],depth+1)
        if op=='add':return plus(a,b)
        if op=='sub':return plus(a,{c:poly([-x for x in p]) for c,p in b.items()})
        if op=='mul':return times(a,b)
        if op=='div':
            d=scalar(b)
            if not d:raise InvalidCertificate('zero phase denominator')
            return {c:poly([x/d for x in p]) for c,p in a.items()}
        if op=='mod':
            p=single_poly(a);m=integer(scalar(b))
            if m<=0 or any(x.denominator!=1 for x in p) or any(integer(x)%m for x in p[1:]):raise InvalidCertificate('nonperiodic remainder phase')
            return clean({1:poly([integer(p[0])%m])})
        if op=='pow':
            try:k=integer(scalar(b))
            except InvalidCertificate:k=None
            if k is not None:
                try:base=scalar(a)
                except InvalidCertificate:base=None
                if base is not None:
                    if abs(k)>4096 or max(abs(base.numerator).bit_length(),base.denominator.bit_length())*abs(k)>8192 or not base and k<0:raise InvalidCertificate('constant phase power cap')
                    return clean({1:poly([base**k])})
                if not 0<=k<=10:raise InvalidCertificate('phase polynomial power cap')
                out={1:(Q(1),)}
                for _ in range(k):out=times(out,a)
                return out
            base=integer(scalar(a));p=single_poly(b)
            if not base or len(p)>2 or any(x.denominator!=1 for x in p):raise InvalidCertificate('affine phase exponent required')
            shift=integer(p[0]);slope=integer(p[1]) if len(p)>1 else 0
            if slope<0 or slope>512 or abs(shift)>4096 or abs(base).bit_length()*max(slope,abs(shift),1)>8192:raise InvalidCertificate('phase exponential cap')
            rate=base**slope
            return {rate:poly([Q(base)**shift])}
        raise InvalidCertificate('unrecognized phase operation')
    return clean(ev(tree))

def dense_product(a,b):
    result=[0]*(len(a)+len(b)-1)
    for n in range(len(result)):
        result[n]=sum(a[j]*b[n-j] for j in range(max(0,n-len(b)+1),min(n,len(a)-1)+1))
    return result
def phase_value(expression,t):return sum(sum(x*t**j for j,x in enumerate(p))*Q(c)**t for c,p in expression.items())

def verify_model(parsed,model):
    tree=parsed['expanded_ast'];digest=hashlib.sha256(json.dumps(tree,separators=(',',':')).encode()).hexdigest()
    if digest!=model['expanded_ast_sha256'] or model['first_index']!=parsed['domain']['first_index']:raise InvalidCertificate('source/domain model binding mismatch')
    q=model['period'];order=model['order']
    if type(q) is not int or not 1<=q<=32 or type(order) is not int or not 1<=order<=64:raise InvalidCertificate('model resource bounds')
    roots={};den=[1]
    for factor in model['factors']:
        rate=int(factor['rate']);multiplicity=factor['multiplicity']
        if str(rate)!=factor['rate'] or rate==0 or rate in roots or type(multiplicity) is not int or not 1<=multiplicity<=11:raise InvalidCertificate('invalid annihilator factor')
        roots[rate]=multiplicity
        for _ in range(multiplicity):den=dense_product(den,[1]+[0]*(q-1)+[-rate])
    p=list(map(int,model['p']));Qx=list(map(int,model['q']))
    if len(den)!=order+1 or len(Qx)!=len(den) or not Qx[0] or len(p)>order or any(x*Qx[0]!=y for x,y in zip(den,Qx)):raise InvalidCertificate('prescribed denominator mismatch')
    first=int(model['first_index']);phases=[]
    for r in range(q):
        expression=phase_expression(tree,first,r,q)
        if any(c not in roots or len(poly)>roots[c] for c,poly in expression.items()):raise InvalidCertificate('phase not annihilated by the declared factors')
        phases.append(expression)
    seeds=[phase_value(phases[n%q],n//q) for n in range(order)]
    if list(map(str,seeds))!=model['seeds']:raise InvalidCertificate('source seed mismatch')
    for n in range(order):
        value=sum(Qx[j]*seeds[n-j] for j in range(n+1))
        if value!=(p[n] if n<len(p) else 0):raise InvalidCertificate('initial numerator identity mismatch')
    binding=hashlib.sha256(json.dumps(dict(ast=digest,first_index=model['first_index'],period=q,p=model['p'],q=model['q']),sort_keys=True,separators=(',',':')).encode()).hexdigest()
    return dict(record_id='SFA-08:model-certificate:'+binding,model_binding_sha256=binding,status='EXACT_FOR_PARSED_EXPRESSION',method='Independent symbolic residue polynomials plus prescribed annihilator and initial numerator identities',phase_count=q,annihilator_order=order,initial_values_checked=order,phases=[{str(c):list(map(str,p)) for c,p in sorted(e.items())} for e in phases],source_identity='CONDITIONAL',scope='All local m>=0 for f(first_index+m) over Q, using the supplied completely parsed expression. This is not a proof of OEIS source identity, a recurrence fit, a minimal-order claim or a modular decoder.')
