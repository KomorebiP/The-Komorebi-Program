"""Exact rational GF declarations with implicit multiplication and index guards."""
import re
from fractions import Fraction as F
from expressions import *

def trim(p):
    while len(p)>1 and not p[-1]:p.pop()
    return p
def pmul(a,b):return trim(mul(a,b))
def padd(a,b):return trim(add(a,b))
def power(a,k):
    need(k<=128,'rational power cap');r=[F(1)]
    for _ in range(k):r=pmul(r,a)
    return r
def quotient(x):
    op=x[0]
    if op=='n':return [F(0),F(1)],[F(1)]
    if op=='const':return [F(x[1],x[2])],[F(1)]
    if op=='neg':
        p,q=quotient(x[1]);return [-v for v in p],q
    need(op in ('add','sub','mul','div','pow'),'not rational GF grammar')
    p,q=quotient(x[1])
    if op=='pow':
        v=polynomial(x[2]);need(len(v)==1 and v[0].denominator==1,'constant GF exponent');k=int(v[0])
        if k<0:p,q=q,p;k=-k
        return power(p,k),power(q,k)
    r,s=quotient(x[2])
    if op=='mul':return pmul(p,r),pmul(q,s)
    if op=='div':need(any(r),'zero GF denominator');return pmul(p,s),pmul(q,r)
    return padd(pmul(p,s),[(-1 if op=='sub' else 1)*v for v in pmul(r,q)]),pmul(q,s)
def coefficients(p,q,N):
    a=[]
    for j in range(N):a.append(((p[j] if j<len(p) else 0)-sum(q[k]*a[j-k] for k in range(1,min(j+1,len(q)))))/q[0])
    return a
def compile_rational(body,o,terms):
    s=clause(body)
    patterns=[r'(?:g\.\s*f\.|[Oo]\.?\s*g\.?\s*f\.?|ordinary generating function|generating function)\s*[:=]\s*(?:A\([xztq]\)\s*=\s*)?(.+)',
              r'(?:Expansion of|Coefficients in (?:the )?expansion of|Expansion of (?:the )?g\.f\.:?)\s+(.+)']
    m=next((m for pat in patterns if (m:=re.fullmatch(pat,s,re.I))),None);need(m,'not a rational GF declaration')
    expr=m[1];variables=set(re.findall(r'\b[xztq]\b',expr));need(len(variables)==1,'single GF variable')
    var=next(iter(variables));x=parse(re.sub(r'\b'+var+r'\b','n',expr))
    p,q=quotient(x);p,q=trim(p),trim(q);need(any(q),'zero GF denominator')
    if not any(p):p,q=[F(0)],[F(1)]
    while not q[0] and not p[0] and len(q)>1 and len(p)>1:p=p[1:];q=q[1:]
    need(q[0]!=0,'GF pole at origin');v=q[0];p,q=[v0/v for v0 in p],[v0/v for v0 in q]
    need(all(v.denominator==1 for v in p+q),'nonintegral rational GF presentation');p,q=list(map(int,p)),list(map(int,q))
    for convention,shift in [('mathematical',o),('local',0)]:
        all_values=coefficients(list(map(F,p)),list(map(F,q)),len(terms)+shift)
        if all_values[shift:]!=terms:continue
        if shift:
            # (G - its first o coefficients) / x^o is the local-index GF.
            product=pmul(list(map(F,q)),all_values[:shift]);pp=padd(list(map(F,p)),[-v for v in product]);need(all(not v for v in pp[:shift]),'GF shift identity');pp=trim(pp[shift:] or [F(0)])
        else:pp=list(map(F,p))
        need(all(v.denominator==1 for v in pp),'integer local GF')
        return {'p':list(map(int,pp)),'q':q,'coefficient_convention':convention,'source_expression':expr}
    raise Reject('rational GF source coefficient mismatch')
