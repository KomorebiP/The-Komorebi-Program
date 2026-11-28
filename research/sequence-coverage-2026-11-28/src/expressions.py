"""Strict total integer expression compiler. No eval, fitting, or source execution."""
import math,re
from fractions import Fraction as F
from functools import lru_cache

class Reject(Exception):pass
def need(x,why):
    if not x:raise Reject(why)
def node(op,*args):return [op,*args]
TOKEN=re.compile(r'\s*(A\d{6}|\d+(?:\.\d+)?|[A-Za-z_]\w*|\*\*|[+*/%^(),!\-])')
FUNCS={'c':'binomial','binom':'binomial','binomial':'binomial','factorial':'factorial','floor':'floor','ceil':'ceil','ceiling':'ceil','abs':'abs','gcd':'gcd','lcm':'lcm','min':'min','max':'max','isqrt':'isqrt','fibonacci':'fib','fib':'fib','catalan':'catalan','sigma':'sigma','phi':'phi','eulerphi':'phi','mu':'mu','moebius':'mu','mobius':'mu','omega':'omega','bigomega':'bigomega'}

class Parser:
    def __init__(self,s):
        need(len(s)<=900,'expression length cap');self.t=[];pos=0
        while pos<len(s):
            m=TOKEN.match(s,pos)
            if not m:
                need(not s[pos:].strip(),'unsupported lexical token');break
            self.t.append(m[1]);pos=m.end()
        need(len(self.t)<=240,'token cap');self.t.append('END');self.i=0
    def take(self):v=self.t[self.i];self.i+=1;return v
    def peek(self):return self.t[self.i]
    def parse(self):
        x=self.expr(0);need(self.peek()=='END','trailing mathematical clause');return x
    def expr(self,bp):
        t=self.take()
        if t in ('+','-'):x=self.expr(25);x=node('neg',x) if t=='-' else x
        elif t=='(':
            x=self.expr(0);need(self.take()==')','closing parenthesis')
        elif re.fullmatch(r'\d+(?:\.\d+)?',t):
            f=F(t);x=['const',f.numerator,f.denominator]
        elif t in ('n','k'):x=[t]
        elif t in FUNCS or t.lower() in FUNCS or re.fullmatch(r'A\d{6}',t):
            need(self.take()=='(','function call required');args=[]
            if self.peek()!=')':
                while True:
                    args.append(self.expr(0))
                    if self.peek()!=',':break
                    self.take()
            need(self.take()==')','function closing parenthesis')
            x=['ref',int(t[1:]),args[0]] if re.fullmatch(r'A\d{6}',t) and len(args)==1 else ['call',FUNCS.get(t,FUNCS.get(t.lower(),t)),*args]
        else:raise Reject('unknown symbol '+t)
        while True:
            t=self.peek()
            if t=='!':
                if 40<bp:break
                self.take();x=['call','factorial',x];continue
            implicit=t=='(' or t in ('n','k') or bool(re.fullmatch(r'\d+(?:\.\d+)?|A\d{6}',t)) or t.lower() in FUNCS
            if implicit:op='*';lb,rb=20,21
            elif t in ('+','-'):op=t;lb,rb=10,11
            elif t in ('*','/','%'):op=t;lb,rb=20,21
            elif t in ('^','**'):op='^';lb,rb=30,30
            else:break
            if lb<bp:break
            if not implicit:self.take()
            x=node({'+':'add','-':'sub','*':'mul','/':'div','%':'mod','^':'pow'}[op],x,self.expr(rb))
        return x

def parse(s):return Parser(s).parse()
def add(a,b):
    z=[F(0)]*max(len(a),len(b))
    for i,v in enumerate(a):z[i]+=v
    for i,v in enumerate(b):z[i]+=v
    while len(z)>1 and not z[-1]:z.pop()
    return z
def mul(a,b):
    need(len(a)+len(b)<=66,'polynomial degree cap');z=[F(0)]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):z[i+j]+=v*w
    return z
def polynomial(x):
    op=x[0]
    if op=='const':return [F(x[1],x[2])]
    if op=='n':return [F(0),F(1)]
    if op=='neg':return [-c for c in polynomial(x[1])]
    if op in ('add','sub'):
        a,b=polynomial(x[1]),polynomial(x[2]);return add(a,b if op=='add' else [-v for v in b])
    if op=='mul':return mul(polynomial(x[1]),polynomial(x[2]))
    if op=='div':
        a,b=polynomial(x[1]),polynomial(x[2]);need(len(b)==1 and b[0]!=0,'nonconstant polynomial denominator');return [v/b[0] for v in a]
    if op=='pow':
        a,b=polynomial(x[1]),polynomial(x[2]);need(len(b)==1 and b[0].denominator==1 and 0<=b[0]<=32,'polynomial exponent')
        r=[F(1)]
        for _ in range(int(b[0])):r=mul(r,a)
        return r
    raise Reject('not polynomial')
def peval(p,n):
    r=F(0)
    for c in reversed(p):r=r*n+c
    return r
def affine(x):
    p=polynomial(x);need(len(p)<=2 and all(v.denominator==1 for v in p),'affine integer guard');return (int(p[1]) if len(p)>1 else 0),int(p[0])
def nonnegative(x,o,strict=False):
    try:
        p=polynomial(x)
        # Translate to t=n-o. Nonnegative coefficients prove the guard on N.
        c=[sum(p[j]*math.comb(j,i)*o**(j-i) for j in range(i,len(p))) for i in range(len(p))]
        return all(v>=0 for v in c) and (not strict or c[0]>0)
    except Reject:
        if x[0]=='call' and x[1]=='factorial':return True
        if x[0]=='pow' and x[1][0]=='const' and F(x[1][1],x[1][2])>0:return True
        if x[0]=='mul':return nonnegative(x[1],o,strict) and nonnegative(x[2],o,strict)
        return False
def integral_polynomial(x,o):
    p=polynomial(x);a=[peval(p,o+i) for i in range(len(p))];newton=[]
    while a:newton.append(a[0]);a=[v-u for u,v in zip(a,a[1:])]
    need(all(v.denominator==1 for v in newton),'noninteger polynomial Newton coefficient')
    return [int(v) for v in newton]

def lower_bound(x,o,parents):
    try:
        p=polynomial(x);c=[sum(p[j]*math.comb(j,i)*o**(j-i) for j in range(i,len(p))) for i in range(len(p))]
        if all(v>=0 for v in c[1:]):return c[0]
    except Reject:pass
    op=x[0]
    if op=='ref':return parents.get(x[1],{}).get('lower')
    if op in ('add','mul'):
        a,b=lower_bound(x[1],o,parents),lower_bound(x[2],o,parents)
        if a is not None and b is not None:
            if op=='add':return a+b
            if a>=0 and b>=0:return a*b
    if op=='call':
        if x[1] in ('abs','gcd','lcm','isqrt','fib','catalan','sigma','phi','omega','bigomega','factorial','binomial'):return 0 if x[1] not in ('factorial','catalan','sigma','phi') else 1
        a=lower_bound(x[2],o,parents)
        if a is not None and x[1] in ('floor','ceil'):return math.floor(a) if x[1]=='floor' else math.ceil(a)
    return None

ARITY={'binomial':2,'factorial':1,'floor':1,'ceil':1,'abs':1,'gcd':2,'lcm':2,'min':2,'max':2,'isqrt':1,'fib':1,'catalan':1,'sigma':1,'phi':1,'mu':1,'omega':1,'bigomega':1}
def validate(x,o,parents,allow_refs=True):
    """Return Z or Q and prove totality on every n>=o."""
    op=x[0]
    if op=='sum':
        from finite_sums import validate_sum
        return validate_sum(x,o,parents)
    if op=='const':return 'Z' if x[2]==1 else 'Q'
    if op=='n':return 'Z'
    if op=='neg':return validate(x[1],o,parents,allow_refs)
    if op=='ref':
        need(allow_refs and x[1] in parents,'unavailable parent')
        need(validate(x[2],o,parents,allow_refs)=='Z','parent integer index')
        low=lower_bound(x[2],o,parents);need(low is not None and low>=parents[x[1]]['offset'],'parent all-index domain');return 'Z'
    if op in ('add','sub','mul','div','mod','pow'):
        t=[validate(c,o,parents,allow_refs) for c in x[1:]]
        if op=='div':
            need(nonnegative(x[2],o,True) or nonnegative(['neg',x[2]],o,True),'denominator may vanish')
            try:integral_polynomial(x,o);return 'Z'
            except Reject:return 'Q'
        if op=='pow':
            low=lower_bound(x[2],o,parents)
            need(t[1]=='Z' and (nonnegative(x[2],o) or low is not None and low>=0),'nonnegative exponent domain')
        if op=='mod':need(t==['Z','Z'] and nonnegative(x[2],o,True),'positive integer modulus')
        return 'Z' if all(v=='Z' for v in t) else 'Q'
    if op=='call':
        f=x[1];need(f in ARITY and len(x)-2==ARITY[f],'function arity')
        ts=[validate(c,o,parents,allow_refs) for c in x[2:]]
        if f in ('floor','ceil'):return 'Z'
        if f in ('min','max','abs'):return 'Z' if all(t=='Z' for t in ts) else 'Q'
        need(all(t=='Z' for t in ts),'integer function arguments')
        if f in ('factorial','binomial','isqrt','fib','catalan'):
            need(all(nonnegative(c,o) or (lower_bound(c,o,parents) is not None and lower_bound(c,o,parents)>=0) for c in x[2:]),'nonnegative function domain')
        if f in ('sigma','phi','mu','omega','bigomega'):need(nonnegative(x[2],o,True),'positive arithmetic domain')
        return 'Z'
    raise Reject('unsupported AST')

def dependencies(x):
    if x[0]=='ref':return {x[1]}|dependencies(x[2])
    start=2 if x[0]=='call' else 1
    return set().union(*(dependencies(c) for c in x[start:] if isinstance(c,list))) if len(x)>start else set()

def factors(n):
    r=[];p=2
    while p*p<=n:
        if n%p==0:
            e=0
            while n%p==0:n//=p;e+=1
            r.append((p,e))
        p+=1
    if n>1:r.append((n,1))
    return r
@lru_cache(maxsize=10000)
def fib(n):
    if n==0:return 0
    def pair(k):
        if not k:return 0,1
        a,b=pair(k//2);c=a*(2*b-a);d=a*a+b*b
        return (d,c+d) if k%2 else (c,d)
    return pair(n)[0]
def evaluate(x,n,parent_value,budget=None,k=None):
    if budget is None:budget=[30000]
    budget[0]-=1;need(budget[0]>=0,'operation cap');op=x[0]
    if op=='const':return F(x[1],x[2])
    if op=='n':return F(n)
    if op=='k':need(k is not None,'unbound summation variable');return F(k)
    if op=='sum':
        upper=(n+x[2])//(x[4] if len(x)==5 else 1)
        need(upper-x[1]<=10000,'finite sum length cap')
        return sum((evaluate(x[3],n,parent_value,budget,k=j) for j in range(x[1],upper+1)),F(0))
    if op=='ref':
        index=evaluate(x[2],n,parent_value,budget,k);need(index.denominator==1,'parent integer index');return F(parent_value(x[1],int(index)))
    a=[evaluate(c,n,parent_value,budget,k) for c in x[2:]] if op=='call' else [evaluate(c,n,parent_value,budget,k) for c in x[1:]]
    if op=='neg':z=-a[0]
    elif op=='add':z=a[0]+a[1]
    elif op=='sub':z=a[0]-a[1]
    elif op=='mul':z=a[0]*a[1]
    elif op=='div':z=a[0]/a[1]
    elif op=='mod':z=a[0]%a[1]
    elif op=='pow':
        need(a[1].denominator==1 and 0<=a[1]<=20000,'exponent cap');e=int(a[1]);need(max(abs(a[0].numerator).bit_length(),a[0].denominator.bit_length())*e<=200000,'power bit cap');z=a[0]**e
    elif op=='call':
        f=x[1]
        if f=='floor':z=a[0].numerator//a[0].denominator
        elif f=='ceil':z=-((-a[0].numerator)//a[0].denominator)
        elif f in ('abs','min','max'):z={'abs':abs,'min':min,'max':max}[f](*a)
        else:
            need(all(v.denominator==1 for v in a),'integer evaluation');v=list(map(int,a));need(max(map(abs,v))<=20000,'function argument cap')
            if f=='factorial':z=math.factorial(v[0])
            elif f=='binomial':z=math.comb(*v) if 0<=v[1]<=v[0] else 0
            elif f=='isqrt':z=math.isqrt(v[0])
            elif f=='fib':z=fib(v[0])
            elif f=='catalan':z=math.comb(2*v[0],v[0])//(v[0]+1)
            elif f in ('gcd','lcm'):z=getattr(math,f)(*v)
            else:
                fs=factors(v[0])
                if f=='sigma':z=math.prod((p**(e+1)-1)//(p-1) for p,e in fs)
                elif f=='phi':z=math.prod(p**(e-1)*(p-1) for p,e in fs)
                elif f=='mu':z=0 if any(e>1 for _,e in fs) else (-1)**len(fs)
                elif f=='omega':z=len(fs)
                else:z=sum(e for _,e in fs)
    else:raise Reject('evaluation AST')
    z=F(z);need(max(abs(z.numerator).bit_length(),z.denominator.bit_length())<=200000,'result bit cap');return z

UNCERTAIN=re.compile(r'\b(conjectur\w*|empirical|guess\w*|apparently|seems|assuming|probably|approximately|asymptotic|heuristic)\b',re.I)
def clause(body):
    need(not UNCERTAIN.search(body),'source uncertainty')
    return re.split(r'\s+-\s+_[^_]+_',body,maxsplit=1)[0].strip().rstrip('.')
def direct(body):
    s=clause(body);m=re.fullmatch(r'a\(n\)\s*=\s*(.+)',s,re.I);need(m,'not a direct declaration')
    return parse(m[1])
