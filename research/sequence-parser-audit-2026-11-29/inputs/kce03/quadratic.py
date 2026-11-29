"""Guarded exact quadratic-surd integer models. Author: Komorebi P."""
import copy,json,math,re
from fractions import Fraction as F
import legacy_expressions as E
Reject=E.Reject
need=E.need
E.FUNCS['sqrt']='sqrt'
Z=lambda n:['const',int(n),1]
ZERO=Z(0);ONE=Z(1)

def const(x):
    try:
        p=E.polynomial(x)
        return p[0] if len(p)==1 else None
    except Reject:return None
def plus(a,b):
    if const(a)==0:return b
    if const(b)==0:return a
    return ['add',a,b]
def minus(a):
    v=const(a)
    return ['const',-v.numerator,v.denominator] if v is not None else ['neg',a]
def times(a,b):
    if const(a)==0 or const(b)==0:return ZERO
    if const(a)==1:return b
    if const(b)==1:return a
    return ['mul',a,b]
def power(a,n):return ONE if n==0 else a if n==1 else ['pow',a,Z(n)]
def contains_sqrt(x):return x[:2]==['call','sqrt'] or any(contains_sqrt(c) for c in x[1:] if isinstance(c,list))
def key(x):
    try:return ['polynomial',[[v.numerator,v.denominator] for v in E.polynomial(x)]]
    except Reject:return x
def guard(x,o,strict=False):
    """Sufficient lower guard; Newton basis is nonnegative at integer t>=0."""
    try:
        p=E.polynomial(x);values=[E.peval(p,o+i) for i in range(len(p))];c=[]
        while values:c.append(values[0]);values=[b-a for a,b in zip(values,values[1:])]
        if all(v>=0 for v in c) and (not strict or c[0]>0):return {'method':'nonnegative_newton','coefficients':[[v.numerator,v.denominator] for v in c],'offset':o,'strict':strict}
    except Reject:pass
    if not strict and (x[0]=='mul' and key(x[1])==key(x[2]) or x[0]=='pow' and const(x[2]) is not None and const(x[2]).denominator==1 and const(x[2])>=0 and const(x[2])%2==0):return {'method':'real_even_power','offset':o,'strict':False}
    if E.nonnegative(x,o,strict):return {'method':'inherited_nonnegative_guard','offset':o,'strict':strict}
    low=E.lower_bound(x,o,{})
    if low is not None and (low>0 if strict else low>=0):return {'method':'inherited_lower_bound','bound':[F(low).numerator,F(low).denominator],'offset':o,'strict':strict}
    raise Reject('quadratic domain lower bound not established')
def integer(x,o):
    try:
        if E.validate(x,o,{})=='Z':return
    except Reject:pass
    E.integral_polynomial(x,o)

class Compiler:
    def __init__(self,o):self.o=o;self.guards=[];self.roots=0
    def obligation(self,x,kind):
        integer(x,self.o)
        if kind=='nonnegative':proof=guard(x,self.o)
        else:
            try:proof=guard(x,self.o,True)
            except Reject:proof=guard(minus(x),self.o,True)
        self.guards.append(dict(expression=x,kind=kind,proof=proof))
    def regular(self,q):
        a,b,c,d=q;integer(a,self.o);integer(b,self.o);self.obligation(d,'nonzero')
        try:guard(d,self.o,True)
        except Reject:a,b,d=minus(a),minus(b),minus(d)
        return a,b,c,d
    def combine(self,x,y,op):
        a,b,c,d=x;e,f,g,h=y
        if const(b)==0:c=None
        if const(f)==0:g=None
        need(c is None or g is None or key(c)==key(g),'multiple independent radicands')
        rad=c if c is not None else g
        if op in ('add','sub'):
            if op=='sub':e,f=minus(e),minus(f)
            q=(plus(times(a,h),times(e,d)),plus(times(b,h),times(f,d)),rad,times(d,h))
        elif op=='mul':q=(plus(times(a,e),times(times(b,f),rad if rad is not None else ZERO)),plus(times(a,f),times(b,e)),rad,times(d,h))
        else:
            norm=plus(times(e,e),minus(times(times(f,f),rad if rad is not None else ZERO)))
            # Every divisor's norm is checked before cancellation. A nonzero
            # norm is sufficient for the real divisor itself to be nonzero.
            self.obligation(norm,'nonzero')
            q=(times(h,plus(times(a,e),minus(times(times(b,f),rad if rad is not None else ZERO)))),times(h,plus(times(b,e),minus(times(a,f)))),rad,times(d,norm))
        return q
    def quadratic(self,x):
        op=x[0]
        if op=='const':return Z(x[1]),ZERO,None,Z(x[2])
        if op=='n':return x,ZERO,None,ONE
        if op=='neg':
            a,b,c,d=self.quadratic(x[1]);return minus(a),minus(b),c,d
        if op in ('add','sub','mul','div'):return self.combine(self.quadratic(x[1]),self.quadratic(x[2]),op)
        if op=='call' and x[1]=='sqrt' and len(x)==3:
            a,b,c,d=self.regular(self.quadratic(x[2]));need(const(b)==0,'nested radical');rad=times(a,d);self.obligation(rad,'nonnegative');self.roots+=1
            v=const(rad)
            if v is not None and v.denominator==1 and v>=0 and math.isqrt(v.numerator)**2==v:return Z(math.isqrt(v.numerator)),ZERO,None,d
            return ZERO,ONE,rad,d
        if op=='pow':
            a=self.quadratic(x[1]);n=const(x[2])
            if n is not None and n.denominator==1 and 0<=n<=8:
                r=(ONE,ZERO,None,ONE)
                for _ in range(int(n)):r=self.combine(r,a,'mul')
                return r
            need(const(a[1])==0,'nonconstant radical exponent');integer(x[2],self.o);guard(x[2],self.o)
            self.regular(a)
            return ['pow',a[0],x[2]],ZERO,None,['pow',a[3],x[2]]
        need(not contains_sqrt(x),'unsupported radical operation');integer(x,self.o)
        return x,ZERO,None,ONE
    def lower(self,x):
        if x[0]=='call' and x[1] in ('floor','ceil') and len(x)==3 and contains_sqrt(x[2]):
            a,b,c,d=self.regular(self.quadratic(x[2]));need(c is not None or const(b)==0,'radical normal form')
            return ['qfloor',x[1],a,b,c or ZERO,d]
        return [x[0],*[self.lower(v) if isinstance(v,list) else v for v in x[1:]]]

def validate_outer(x,o):
    if x[0]=='qfloor':return 'Z'
    if x[0]=='const':return 'Z' if x[2]==1 else 'Q'
    if x[0]=='n':return 'Z'
    if x[0]=='neg':return validate_outer(x[1],o)
    if x[0] in ('add','sub','mul','div','pow','mod'):
        a,b=validate_outer(x[1],o),validate_outer(x[2],o)
        if x[0]=='div':
            try:E.integral_polynomial(x,o);return 'Z'
            except Reject:pass
            need(const(x[2]) in (-1,1) or guard(x[2],o,True) or guard(minus(x[2]),o,True),'outer denominator')
            return 'Z' if a=='Z' and const(x[2]) in (-1,1) else 'Q'
        if x[0]=='pow':integer(x[2],o);guard(x[2],o)
        if x[0]=='mod':need(a==b=='Z','modulo integer arguments');guard(x[2],o,True)
        return 'Z' if a==b=='Z' else 'Q'
    if x[0]=='call':
        f=x[1];need(f in E.ARITY and len(x)-2==E.ARITY[f],'unsupported outer function');types=[validate_outer(c,o) for c in x[2:]]
        if f in ('floor','ceil'):return 'Z'
        if f in ('abs','min','max'):return 'Z' if all(v=='Z' for v in types) else 'Q'
        need(not any(has_qfloor(c) for c in x[2:]),'outer special-function domain');return E.validate(x,o,{})
    raise Reject('unsupported outer AST')
def has_qfloor(x):return x[0]=='qfloor' or any(has_qfloor(c) for c in x[1:] if isinstance(c,list))

def source_expression(body,o):
    s=E.clause(body);s=re.sub(r'\s*\(End\)\s*$','',s,flags=re.I).strip()
    domain=re.search(r'(?:,\s*|\s+for\s+)n\s*(>=|>)\s*(-?\d+)\s*$',s,re.I)
    if domain:
        bound=int(domain[2])+(domain[1]=='>');need(bound<=o,'source starts after archived offset');s=s[:domain.start()].strip()
    m=re.fullmatch(r'a\(n\)\s*=\s*(.+)',s,re.I);need(m,'not an explicit declaration');rhs=m[1]
    # A single constant alias is expanded literally, with no inferred value.
    alias=re.fullmatch(r'(.+?)(?:,\s*where\s+|\s+where\s+|,\s*)([A-Za-z_]\w*)\s*=\s*([^=]+)',rhs,re.I)
    if alias:
        rhs,name,value=alias.groups();need(name.lower() not in ({'n','k','a'} | (set(E.FUNCS)-{'phi'})),'reserved source alias');need(not re.search(r'\b'+re.escape(name)+r'\s*\(',rhs),'function used as constant alias');need(re.search(r'\b'+re.escape(name)+r'\b',rhs),'unused source alias');a=E.parse(value);need(not any(re.fullmatch(r'n|k',t) for t in E.Parser(value).t),'nonconstant source alias')
        rhs=re.sub(r'\b'+re.escape(name)+r'\b','('+value+')',rhs)
    ast=E.parse(rhs);need(contains_sqrt(ast),'no square-root expression');return ast

def compile_model(body,o):
    need(type(o) is int and o>=0,'nonnegative offset');source=source_expression(body,o);c=Compiler(o);model=c.lower(source)
    need(has_qfloor(model),'radical is not enclosed in floor or ceiling');need(validate_outer(model,o)=='Z','outer integrality not established')
    need(len(json.dumps(model))<=40000,'normal form size cap')
    return {'source_ast':source,'ast':model,'guards':c.guards,'root_occurrences':c.roots,'offset':o,'theorem':'KCE03-T01--T03','coefficient_domain':'Z with principal nonnegative real square roots'}

def evaluate(x,n):
    if x[0]=='qfloor':
        _,mode,a,b,c,d=x;A,B,C,D=[E.evaluate(v,n,forbid_parent) for v in (a,b,c,d)];need(all(v.denominator==1 for v in (A,B,C,D)) and C>=0 and D>0,'certified domain violated');A,B,C,D=map(int,(A,B,C,D))
        if mode=='ceil':A,B=-A,-B
        r=integer_surd_floor(A,B,C,D)
        return F(-r if mode=='ceil' else r)
    if not has_qfloor(x):return E.evaluate(x,n,forbid_parent)
    lowered=[x[0]]
    for child in x[1:]:
        if isinstance(child,list):
            v=evaluate(child,n);lowered.append(['const',v.numerator,v.denominator])
        else:lowered.append(child)
    return E.evaluate(lowered,n,forbid_parent)

def forbid_parent(*args):raise Reject('parent references outside this grammar')

def integer_surd_floor(a,b,c,d):
    need(all(type(x) is int for x in (a,b,c,d)) and c>=0 and d>0,'integer surd floor domain')
    rad=b*b*c;root=math.isqrt(rad)
    return (a+root)//d if b>=0 else (a-root-(root*root!=rad))//d
