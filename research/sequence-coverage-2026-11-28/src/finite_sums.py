"""Finite integer sums with a proved affine triangular argument domain."""
import re
from fractions import Fraction as F
from expressions import *

def affine2(x):
    op=x[0]
    if op=='n':return F(1),F(0),F(0)
    if op=='k':return F(0),F(1),F(0)
    if op=='const':return F(0),F(0),F(x[1],x[2])
    if op=='neg':return tuple(-v for v in affine2(x[1]))
    if op in ('add','sub'):
        a,b=affine2(x[1]),affine2(x[2]);return tuple(v+(-1 if op=='sub' else 1)*w for v,w in zip(a,b))
    if op in ('mul','div'):
        a,b=affine2(x[1]),affine2(x[2])
        if op=='div':need(b[:2]==(0,0) and b[2]!=0,'affine sum denominator');return tuple(v/b[2] for v in a)
        if a[:2]==(0,0):return tuple(a[2]*v for v in b)
        if b[:2]==(0,0):return tuple(b[2]*v for v in a)
    raise Reject('not bivariate affine')
def guard2(x,o,l,c,minimum=0,d=1):
    try:
        A,B,C=affine2(x);n0=max(o,d*l-c)
        return all(v.denominator==1 for v in (A,B,C)) and A>=0 and A+B/d>=0 and A*n0+B*l+C>=minimum and (A+B/d)*n0+B*c/d+C>=minimum
    except Reject:return False
def validate_sum(x,o,parents):
    _,l,c,body=x[:4];d=x[4] if len(x)==5 else 1;need(isinstance(l,int) and l>=0 and isinstance(c,int) and type(d) is int and 1<=d<=64,'finite bound grammar')
    def v(y):
        op=y[0]
        if op=='const':return 'Z' if y[2]==1 else 'Q'
        if op in ('n','k'):return 'Z'
        if op=='ref':
            need(y[1] in parents,'unavailable parent');need(guard2(y[2],o,l,c,parents[y[1]]['offset'],d),'summation parent domain');return 'Z'
        if op=='neg':return v(y[1])
        if op in ('add','sub','mul','div','pow','mod'):
            a,b=v(y[1]),v(y[2])
            if op=='pow':need(b=='Z' and guard2(y[2],o,l,c,d=d),'summation exponent guard')
            if op=='div':
                need(guard2(y[2],o,l,c,1,d) or guard2(['neg',y[2]],o,l,c,1,d),'summation denominator may vanish');return 'Q'
            if op=='mod':need(a==b=='Z' and guard2(y[2],o,l,c,1,d),'summation modulus guard')
            return 'Z' if a==b=='Z' else 'Q'
        if op=='call':
            f=y[1];need(f in ARITY and len(y)-2==ARITY[f],'function arity');ts=[v(z) for z in y[2:]]
            if f in ('floor','ceil'):return 'Z'
            need(all(t=='Z' for t in ts),'integer sum function arguments')
            if f in ('factorial','binomial','isqrt','fib','catalan'):need(all(guard2(z,o,l,c,d=d) for z in y[2:]),'summation nonnegative argument')
            if f in ('sigma','phi','mu','omega','bigomega'):need(guard2(y[2],o,l,c,1,d),'summation positive argument')
            return 'Z'
        raise Reject('unsupported summand')
    need(v(body)=='Z','summand integrality not established');return 'Z'

def compile_sum(body):
    s=clause(body);m=re.fullmatch(r'a\(n\)\s*=\s*(.+)',s,re.I);need(m,'not finite sum declaration');rhs=m[1]
    a=re.fullmatch(r'(?:(.+?)\s*\*\s*)?Sum_\{\s*k\s*=\s*(\d+)\s*\.\.\s*([^{}]+?)\s*\}\s*(.+)',rhs,re.I)
    if a:prefix,l,upper,inside=a.groups()
    else:
        a=re.fullmatch(r'(?:(.+?)\s*\*\s*)?sum\((.+),\s*k\s*=\s*(\d+)\s*\.\.\s*(.+)\s*\)',rhs,re.I)
        need(a,'unsupported finite binder');prefix,inside,l,upper=a.groups()
    u=parse(upper);d=1
    if u[0]=='call' and u[1]=='floor' and len(u)==3:
        p=polynomial(u[2]);need(len(p)==2 and p[1]>0,'scaled finite upper bound');den=1/p[1];shift=p[0]*den
        need(den.denominator==1 and 1<=den<=64 and shift.denominator==1,'scaled finite upper bound');d,c=int(den),int(shift)
    else:
        A,c=affine(u);need(A==1,'finite upper bound')
    x=['sum',int(l),c,parse(inside)]
    if d!=1:x.append(d)
    return ['mul',parse(prefix),x] if prefix else x
