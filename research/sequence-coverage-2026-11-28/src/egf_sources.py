"""Integer Hurwitz-series compiler; coefficient convention is mathematical index.

No archived term participates in compilation or an integrality decision.
"""
import math,re
from fractions import Fraction as F
from expressions import Parser,FUNCS,Reject,need,clause,polynomial
FUNCTIONS=('exp','log','sin','cos','sinh','cosh','tan','tanh','sec','sech')
FUNCS.update({f:f for f in FUNCTIONS})

def const(x):
    p=polynomial(x);need(len(p)==1,'constant EGF exponent');return p[0]

def certify(x):
    """Prove all exponential coefficients integral; return exact constant term."""
    try:
        p=polynomial(x)
        need(all((v*math.factorial(i)).denominator==1 for i,v in enumerate(p)), 'nonintegral Hurwitz polynomial')
        return p[0]
    except Reject:pass
    op=x[0]
    if op=='neg':return -certify(x[1])
    if op in ('add','sub','mul','div'):
        # H^m/m! is integral for every integral Hurwitz H with H(0)=0:
        # the coefficient counts unordered blocks (with integer weights).
        if op=='div' and x[1][0]=='pow':
            try:
                m=const(x[1][2]);d=const(x[2])
                if m.denominator==1 and 0<=m<=32 and d==math.factorial(int(m)):
                    need(certify(x[1][1])==0,'divided power constant');return F(1) if m==0 else F(0)
            except Reject:pass
        a,b=certify(x[1]),certify(x[2])
        if op=='add':return a+b
        if op=='sub':return a-b
        if op=='mul':return a*b
        need(abs(b)==1,'Hurwitz inverse constant must be unit');return a/b
    if op=='pow':
        a=certify(x[1]);e=const(x[2]);need(e.denominator==1 and abs(e)<=32,'integer EGF exponent')
        need(e>=0 or abs(a)==1,'negative EGF power constant');return a**int(e)
    if op=='call':
        f=x[1];need(f in FUNCTIONS and len(x)==3,'EGF function grammar');a=certify(x[2])
        if f=='log':need(a==1,'formal log constant');return F(0)
        need(a==0,'formal composition constant')
        return F(1) if f in ('exp','cos','cosh','sec','sech') else F(0)
    raise Reject('not integral Hurwitz grammar')

def product(a,b,N):
    return [sum(math.comb(n,k)*a[k]*b[n-k] for k in range(n+1)) for n in range(N)]

def inverse(a,N):
    need(a[0]!=0,'formal inverse zero');r=[1/a[0]]
    for n in range(1,N):r.append(-sum(math.comb(n,k)*a[k]*r[n-k] for k in range(1,n+1))/a[0])
    return r

def coefficients(x,N):
    need(1<=N<=240,'EGF coefficient cap');op=x[0]
    if op=='const':return [F(x[1],x[2])]+[F(0)]*(N-1)
    if op=='n':return [F(0)]+([F(1)]+[F(0)]*(N-2) if N>1 else [])
    if op=='neg':return [-v for v in coefficients(x[1],N)]
    if op in ('add','sub','mul','div','pow'):
        a=coefficients(x[1],N)
        if op=='pow':
            e=int(const(x[2]));a=inverse(a,N) if e<0 else a;r=[F(1)]+[F(0)]*(N-1)
            for _ in range(abs(e)):r=product(r,a,N)
            return r
        b=coefficients(x[2],N)
        if op=='add':return [v+w for v,w in zip(a,b)]
        if op=='sub':return [v-w for v,w in zip(a,b)]
        return product(a,b if op=='mul' else inverse(b,N),N)
    if op=='call':
        f=x[1];a=coefficients(x[2],N)
        if f in ('sec','sech','tan','tanh'):
            c=coefficients(['call','cosh' if f in ('sech','tanh') else 'cos',x[2]],N)
            return inverse(c,N) if f in ('sec','sech') else product(coefficients(['call','sinh' if f=='tanh' else 'sin',x[2]],N),inverse(c,N),N)
        if f=='log':
            inv=inverse(a,N);return [F(0)]+[sum(math.comb(n,k)*a[k+1]*inv[n-k] for k in range(n+1)) for n in range(N-1)]
        if f=='exp':
            r=[F(1)]
            for n in range(N-1):r.append(sum(math.comb(n,k)*a[k+1]*r[n-k] for k in range(n+1)))
            return r
        s=[F(0)];c=[F(1)];sign=1 if f in ('sinh','cosh') else -1
        for n in range(N-1):
            sn=sum(math.comb(n,k)*a[k+1]*c[n-k] for k in range(n+1))
            cn=sign*sum(math.comb(n,k)*a[k+1]*s[n-k] for k in range(n+1))
            s.append(sn);c.append(cn)
        return s if f in ('sin','sinh') else c
    raise Reject('EGF evaluation grammar')

def compile_egf(body,offset,count):
    s=clause(body);m=re.fullmatch(r'(?:E\.?\s*g\.?\s*f\.?|exponential generating function)\s*[:=]\s*(.+)',s,re.I);need(m,'not explicit EGF declaration')
    rhs=m[1];stride=1
    if rhs.endswith('(even powers only)'):
        need(offset==0,'even EGF offset convention');rhs=rhs[:-18].strip();stride=2
    variables=set(re.findall(r'\b[xztq]\b',rhs));need(len(variables)==1,'single EGF variable');v=next(iter(variables))
    rhs=re.sub(r'\b'+v+r'\b','n',rhs)
    # Only the exact e^(...) spelling is normalized; no source prose discarded.
    rhs=re.sub(r'\be\s*\^\s*\(([^()]*)\)',r'exp(\1)',rhs)
    rhs=re.sub(r'\be\s*\^\s*n\b','exp(n)',rhs)
    def factorial_literal(m):
        k=int(m[1]);need(k<=32,'EGF factorial literal cap');return str(math.factorial(k))
    rhs=re.sub(r'\b(\d+)!',factorial_literal,rhs)
    x=Parser(rhs).parse();certify(x)
    N=stride*(offset+count-1)+1;cs=coefficients(x,N);vals=[cs[stride*n] for n in range(offset,offset+count)]
    need(all(v.denominator==1 for v in vals),'Hurwitz coefficient arithmetic')
    need(all(abs(v.numerator).bit_length()<=200000 for v in vals),'EGF bit cap')
    return {'egf_ast':x,'stride':stride,'coefficient_convention':'a(n)=[x^(stride*n)] F(x) * (stride*n)!','values':list(map(int,vals))}
