"""Independent exact source-tree intervals and quadratic inequality checks.

No producer evaluator, normalizer, guard helper or parser is imported here.
The supplied source AST is still produced by the shared source parser; parser
independence is not claimed. Author: Komorebi P.
"""
import math
from fractions import Fraction as Q
class Refine(Exception):pass
class Unsupported(Exception):pass
def sgn(n):return (n>0)-(n<0)
def surd_sign(u,v,c):
    assert c>=0
    if c==0 or v==0:return sgn(u)
    if u==0:return sgn(v)
    if sgn(u)==sgn(v):return sgn(u)
    return sgn(u)*sgn(u*u-v*v*c)
def floor_witness(a,b,c,d,q):
    return d>0 and c>=0 and surd_sign(a-d*q,b,c)>=0 and surd_sign(a-d*(q+1),b,c)<0
def point(x):v=Q(x);return v,v
def plus(x,y):return x[0]+y[0],x[1]+y[1]
def neg(x):return -x[1],-x[0]
def times(x,y):
    z=[a*b for a in x for b in y];return min(z),max(z)
def divide(x,y):
    if y[0]<=0<=y[1]:raise Refine('denominator interval contains zero')
    return times(x,(1/y[1],1/y[0]))
def sqrt_interval(x,bits):
    if x[0]<0:raise Refine('radicand interval crosses zero')
    scale=1<<bits
    def bound(v,upper):
        product=v.numerator*v.denominator*scale*scale;s=math.isqrt(product)
        assert s*s<=product<(s+1)*(s+1)
        if upper and s*s!=product:s+=1
        return Q(s,v.denominator*scale)
    return bound(x[0],False),bound(x[1],True)
def integer_value(x):
    if x[0]!=x[1] or x[0].denominator!=1:raise Refine('integer not isolated')
    return int(x[0])
def interval(ast,n,bits):
    op=ast[0]
    if op=='const':return point(Q(ast[1],ast[2]))
    if op=='n':return point(n)
    if op in ('k','ref','qfloor'):raise Unsupported(op)
    if op=='call':
        f=ast[1];args=[interval(x,n,bits) for x in ast[2:]]
        if f=='sqrt':return sqrt_interval(args[0],bits)
        if f in ('floor','ceil'):
            fn=math.floor if f=='floor' else math.ceil;lo,hi=map(fn,args[0])
            if lo!=hi:raise Refine('floor boundary not isolated')
            return point(lo)
        if f=='abs':
            lo,hi=args[0];return (Q(0),max(-lo,hi)) if lo<=0<=hi else (min(abs(lo),abs(hi)),max(abs(lo),abs(hi)))
        if f in ('min','max'):
            fn=min if f=='min' else max;return fn(v[0] for v in args),fn(v[1] for v in args)
        a=[integer_value(x) for x in args]
        if f=='factorial':return point(math.factorial(a[0]))
        if f=='binomial':return point(math.comb(*a) if 0<=a[1]<=a[0] else 0)
        if f=='isqrt':return point(math.isqrt(a[0]))
        if f in ('gcd','lcm'):return point(getattr(math,f)(*a))
        if f=='fib':
            u,v=0,1
            for _ in range(a[0]):u,v=v,u+v
            return point(u)
        if f=='catalan':return point(math.comb(2*a[0],a[0])//(a[0]+1))
        raise Unsupported('unimplemented independent arithmetic function '+f)
    if op=='neg':return neg(interval(ast[1],n,bits))
    x,y=[interval(v,n,bits) for v in ast[1:]]
    if op=='add':return plus(x,y)
    if op=='sub':return point(0) if ast[1]==ast[2] else plus(x,neg(y))
    if op=='mul':
        if ast[1]==ast[2] and ast[1][:2]==['call','sqrt']:return interval(ast[1][2],n,bits)
        return times(x,y)
    if op=='div':
        if ast[1]==ast[2] and not y[0]<=0<=y[1]:return point(1)
        return divide(x,y)
    if op=='mod':return point(integer_value(x)%integer_value(y))
    if op=='pow':
        e=integer_value(y);assert 0<=e<=20000
        values=[x[0]**e,x[1]**e]
        if e and e%2==0 and x[0]<=0<=x[1]:values.append(Q(0))
        return min(values),max(values)
    raise Unsupported(op)

def rational_fallback(ast,n):
    """Use exact algebraic simplification only; never a numeric floor evalf."""
    import sympy as S
    def walk(x):
        op=x[0]
        if op=='const':return S.Rational(x[1],x[2])
        if op=='n':return S.Integer(n)
        if op=='neg':return -walk(x[1])
        if op=='call':
            if x[1] in ('floor','ceil'):
                # A whole expression may contain one rational boundary and
                # other unrelated irrational floors that intervals isolate.
                for bits in (16,64,256,1024,4096):
                    try:
                        lo,hi=interval(x,n,bits)
                        if lo==hi:return S.Rational(lo.numerator,lo.denominator)
                    except Refine:pass
            args=[walk(v) for v in x[2:]];f=x[1]
            if f=='sqrt':return S.sqrt(args[0])
            if f in ('floor','ceil'):
                v=S.simplify(args[0])
                if not v.is_Rational:raise Refine('fallback is not an exact rational boundary')
                z=Q(int(v.p),int(v.q));return S.Integer(math.floor(z) if f=='floor' else math.ceil(z))
            if f=='abs':return abs(args[0])
            if f in ('min','max'):return getattr(S,f.title())(*args)
            raise Unsupported(f)
        a,b=[walk(v) for v in x[1:]]
        return {'add':lambda:a+b,'sub':lambda:a-b,'mul':lambda:a*b,'div':lambda:a/b,'pow':lambda:a**b,'mod':lambda:a%b}[op]()
    value=S.simplify(walk(ast))
    if not value.is_Rational:raise Refine('nonrational final value')
    return Q(int(value.p),int(value.q))

def value(ast,n,stats=None):
    for bits in (16,32,64,128,256,512,1024,2048,4096):
        try:
            lo,hi=interval(ast,n,bits)
            if lo==hi:
                if stats is not None:stats['interval_positions']=stats.get('interval_positions',0)+1;stats['max_interval_bits']=max(stats.get('max_interval_bits',0),bits)
                return lo
        except Refine:pass
    v=rational_fallback(ast,n)
    if stats is not None:stats['exact_rational_fallback_positions']=stats.get('exact_rational_fallback_positions',0)+1
    return v

def normalized_value(ast,n,counter):
    """Evaluate exported normal forms, verifying the final integer inequalities."""
    if ast[0]=='qfloor':
        _,mode,*params=ast;a,b,c,d=[int(value(p,n)) for p in params];assert all(value(p,n).denominator==1 for p in params)
        # Isolate the original surd with intervals. The separate inequalities
        # authenticate the resulting integer without trusting an isqrt formula.
        original=['call',mode,['div',['add',['const',a,1],['mul',['const',b,1],['call','sqrt',['const',c,1]]]],['const',d,1]]]
        q=int(value(original,0))
        if mode=='ceil':assert floor_witness(-a,-b,c,d,-q)
        else:assert floor_witness(a,b,c,d,q)
        counter['squared_inequality_checks']=counter.get('squared_inequality_checks',0)+1
        return Q(q)
    if not any(isinstance(v,list) and contains_normalized(v) for v in ast[1:]):return value(ast,n)
    reduced=[ast[0]]
    for child in ast[1:]:
        if isinstance(child,list):
            v=normalized_value(child,n,counter);reduced.append(['const',v.numerator,v.denominator])
        else:reduced.append(child)
    return value(reduced,n)
def contains_normalized(x):return x[0]=='qfloor' or any(contains_normalized(c) for c in x[1:] if isinstance(c,list))
