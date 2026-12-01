"""Structural quasi-exponential bounds, never a recurrence fit. Komorebi P."""
from fractions import Fraction as Q
from math import gcd,lcm,factorial
import hashlib,json
from sequence_context_parser import evaluate_tree,walk,UnsupportedEvaluation

class UnsupportedModel(ValueError):pass

def closed(tree):return not any(t[0]=='n' for t in walk(tree))
def constant(tree):
    if not closed(tree):raise UnsupportedModel('constant expression required')
    try:return evaluate_tree(tree,0)
    except UnsupportedEvaluation as e:raise UnsupportedModel(str(e)) from e
def integer(value):
    if value.denominator!=1:raise UnsupportedModel('integer constant required')
    return value.numerator
def trim(p):
    p=list(map(Q,p))
    while len(p)>1 and not p[-1]:p.pop()
    return p
def padd(a,b):return trim([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))])
def pmul(a,b):
    if len(a)+len(b)>12:raise UnsupportedModel('polynomial degree cap')
    out=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]+=x*y
    return trim(out)
def polynomial(t,first):
    if closed(t):return [constant(t)]
    op=t[0]
    if op=='n':return [Q(0),Q(1)]
    if op=='neg':return [-x for x in polynomial(t[1],first)]
    if op in ('add','sub','mul'):
        a,b=polynomial(t[1],first),polynomial(t[2],first)
        return pmul(a,b) if op=='mul' else padd(a,b if op=='add' else [-x for x in b])
    if op=='div':
        den=constant(t[2])
        if not den:raise UnsupportedModel('zero scalar denominator')
        return [x/den for x in polynomial(t[1],first)]
    if op=='pow':
        k=integer(constant(t[2]));a=polynomial(t[1],first)
        if not 0<=k<=10:raise UnsupportedModel('polynomial exponent cap')
        out=[Q(1)]
        for _ in range(k):out=pmul(out,a)
        return out
    if op=='call' and t[1]=='binomial':
        a=polynomial(t[2],first);k=integer(constant(t[3]))
        if len(a)>2 or any(x.denominator!=1 for x in a) or not 0<=k<=10 or len(a)>1 and a[1]<0 or sum(x*first**i for i,x in enumerate(a))<0:raise UnsupportedModel('binomial affine domain guard')
        out=[Q(1)]
        for j in range(k):out=pmul(out,padd(a,[-j]))
        return [x/factorial(k) for x in out]
    raise UnsupportedModel('not a guarded polynomial')

def checked(period,degrees):
    if not 1<=period<=32 or any(abs(rate).bit_length()>64 or rate==0 or not 0<=d<=10 for rate,d in degrees.items()):raise UnsupportedModel('structural class cap')
    merged={}
    for rate,d in degrees.items():merged[rate**period]=max(merged.get(rate**period,-1),d)
    if period*sum(d+1 for d in merged.values())>64:raise UnsupportedModel('annihilator order cap')
    return period,degrees
def combine(a,b,multiply=False):
    q=lcm(a[0],b[0]);out=dict(a[1]) if not multiply else {}
    if multiply:
        for r,d in a[1].items():
            for s,e in b[1].items():out[r*s]=max(out.get(r*s,-1),d+e)
    else:
        for r,d in b[1].items():out[r]=max(out.get(r,-1),d)
    return checked(q,out)
def support(t,first):
    if closed(t):constant(t);return 1,{1:0}
    op=t[0]
    if op=='n':return 1,{1:1}
    if op=='neg':return support(t[1],first)
    if op in ('add','sub','mul'):return combine(support(t[1],first),support(t[2],first),op=='mul')
    if op=='div':
        den=constant(t[2])
        if not den:raise UnsupportedModel('zero scalar denominator')
        return support(t[1],first)
    if op=='pow':
        if closed(t[2]):
            k=integer(constant(t[2]));a=support(t[1],first)
            if not 0<=k<=10:raise UnsupportedModel('power cap')
            result=(a[0],{1:0})
            for _ in range(k):result=combine(result,a,True)
            return result
        base=integer(constant(t[1]));power=polynomial(t[2],first)
        if not base or abs(base).bit_length()>32 or len(power)>2 or any(x.denominator!=1 for x in power):raise UnsupportedModel('nonzero integer base and affine exponent required')
        slope=int(power[1]) if len(power)>1 else 0
        if not 0<=slope<=16:raise UnsupportedModel('affine exponent slope cap')
        return checked(1,{base**slope:0})
    if op=='mod':
        p=polynomial(t[1],first);m=integer(constant(t[2]))
        if any(x.denominator!=1 for x in p) or m<=0:raise UnsupportedModel('integer polynomial and positive modulus required')
        return checked(m,{1:0})
    if op=='call':
        if t[1] in ('floor','ceil'):
            p=polynomial(t[2],first);q=lcm(*(x.denominator for x in p))
            return checked(q,{1:len(p)-1})
        if t[1]=='binomial':return checked(1,{1:len(polynomial(t,first))-1})
    raise UnsupportedModel('outside structural quasi-exponential grammar')

def dense_mul(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]+=x*y
    return out
def derive_model(parsed):
    first=int(parsed['domain']['first_index']);tree=parsed['expanded_ast'];q,degrees=support(tree,first);roots={}
    for rate,d in degrees.items():roots[rate**q]=max(roots.get(rate**q,0),d+1)
    den=[1]
    for rate,multiplicity in sorted(roots.items()):
        for _ in range(multiplicity):den=dense_mul(den,[1]+[0]*(q-1)+[-rate])
    order=len(den)-1
    try:seeds=[evaluate_tree(tree,first+i) for i in range(order)]
    except UnsupportedEvaluation as e:raise UnsupportedModel(str(e)) from e
    num=[sum(Q(den[j])*seeds[i-j] for j in range(i+1)) for i in range(order)]
    scale=lcm(*(x.denominator for x in num))
    if scale.bit_length()>8192:raise UnsupportedModel('model denominator size cap')
    p=[int(x*scale) for x in num];den=[x*scale for x in den]
    if any(abs(x).bit_length()>8192 for x in p+den):raise UnsupportedModel('model coefficient size cap')
    while len(p)>1 and p[-1]==0:p.pop()
    divisor=gcd(*p,*den)
    p=[x//divisor for x in p];den=[x//divisor for x in den]
    return dict(method='SFA-08:structural-quasi-exponential',first_index=str(first),period=q,degree_bounds={str(r):d for r,d in sorted(degrees.items())},factors=[dict(rate=str(r),multiplicity=m) for r,m in sorted(roots.items())],order=order,p=list(map(str,p)),q=list(map(str,den)),seeds=list(map(str,seeds)),expanded_ast_sha256=hashlib.sha256(json.dumps(tree,separators=(',',':')).encode()).hexdigest(),formal_scope='B(x)=sum(m>=0) f(first_index+m)x^m for this parsed expression only, over Q; no OEIS identity, minimal-order or modular decoding claim.')
