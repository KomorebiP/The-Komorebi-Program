"""Exact quadratic Hankel order from Theorem K and a reduced generating function.

Standard library only. Polynomial lists are in ascending order. Integer weights
are used internally after clearing the three rational denominators together.
"""
import argparse,json
from fractions import Fraction as F
from functools import reduce
from math import comb,gcd,lcm
from pathlib import Path

def trim(p):
    p=list(p)
    while p and not p[-1]:p.pop()
    return p

def mul(p,q):
    if not p or not q:return []
    out=[0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):out[i+j]+=x*y
    return trim(out)

def power(p,n):
    out=[1]
    for _ in range(n):out=mul(out,p)
    return out

def primitive(p):
    p=trim(p)
    if not p:return []
    content=reduce(gcd,(abs(c) for c in p))
    if p[-1]<0:content=-content
    return [c//content for c in p]

def remainder(p,q):
    """Primitive pseudo-remainder: proportional to the Q[x] remainder."""
    p=primitive(p);q=primitive(q)
    if not q:raise ZeroDivisionError('zero polynomial')
    while p and len(p)>=len(q):
        shift=len(p)-len(q);top=p[-1];lead=q[-1]
        p=[lead*c for c in p]
        for j,c in enumerate(q):p[shift+j]-=top*c
        p=primitive(p)
    return p

def poly_gcd(p,q):
    p,q=primitive(p),primitive(q)
    while q:p,q=q,remainder(p,q)
    if p and p[0]<0:p=[-x for x in p]
    return p

def exact_divide(p,q):
    p,q=trim(p),trim(q)
    if not q:raise ZeroDivisionError('zero polynomial')
    out=[0]*max(0,len(p)-len(q)+1)
    while p and len(p)>=len(q):
        k=len(p)-len(q);value,rem=divmod(p[-1],q[-1])
        if rem:raise ArithmeticError('Nonintegral exact polynomial quotient')
        out[k]=value
        for j,c in enumerate(q):p[k+j]-=value*c
        p=trim(p)
    if p:raise ArithmeticError('Nonzero exact polynomial remainder')
    return trim(out)

def bareiss(matrix):
    if not matrix:return 1
    a=[list(r) for r in matrix];sign=previous=1;n=len(a)
    for k in range(n-1):
        if not a[k][k]:
            pivot=next((j for j in range(k+1,n) if a[j][k]),None)
            if pivot is None:return 0
            a[k],a[pivot]=a[pivot],a[k];sign=-sign
        pivot=a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                value=pivot*a[i][j]-a[i][k]*a[k][j]
                a[i][j],rem=divmod(value,previous)
                if rem:raise ArithmeticError('Bareiss exact division failed')
            a[i][k]=0
        previous=pivot
    return sign*a[-1][-1]

def terms(a,b,c,count):
    """Defining determinants, split into their even and odd index blocks."""
    if count<0:raise ValueError('count must be nonnegative')
    if not count:return []
    moments=[(a+b*m+c*m*(m-1))*comb(2*m,m) for m in range(max(1,count))]
    blocks={}
    def block(n,offset):
        key=n,offset
        if key not in blocks:blocks[key]=bareiss([[moments[i+j+offset] for j in range(n)] for i in range(n)])
        return blocks[key]
    return [block((n+1)//2,0)*block(n//2,1) for n in range(count)]

def gamma(a,b,c):
    A=4*a*a;p=-8*a+8*b-24*c
    q=24*a*a-32*a*b-96*a*c+16*b*b
    g=[A*A,A*p,q,p,1]
    k=[16*a**4,16*a*a*(b-2*a),24*a*a-16*a*b+48*a*c,4*(b-2*a),1]
    return mul(mul([-2*a,1],g),k)

def classify(a,b,c):
    values=tuple(F(x) for x in (a,b,c));scale=lcm(*(x.denominator for x in values))
    aa,bb,cc=(int(x*scale) for x in values)
    characteristic=gamma(aa,bb,cc)
    assert len(characteristic)==10 and characteristic[-1]==1
    reversed_gamma=trim(list(reversed(characteristic)))
    denominator=power(reversed_gamma,7)
    prefix=terms(aa,bb,cc,64)
    numerator=trim([sum(denominator[i]*prefix[n-i] for i in range(min(n,len(denominator)-1)+1)) for n in range(64)])
    # Removing gcd(H, reversed_gamma) seven times is gcd(H, D), even when
    # reversed_gamma itself has multiple roots. Each step uses degree <= 9.
    common=[1];reduced=numerator
    for _ in range(7):
        part=poly_gcd(reduced,reversed_gamma)
        if part==[1]:break
        assert part and part[0]==1
        common=mul(common,part);reduced=exact_divide(reduced,part)
    reduced_denominator=exact_divide(denominator,common)
    assert reduced_denominator[0]==1 and reduced[0]==1
    degree=len(reduced_denominator)-1
    recurrence=list(reversed(reduced_denominator))
    # W_scaled[N] = scale**N * W_original[N].
    recurrence=[F(x,scale**(degree-i)) for i,x in enumerate(recurrence)]
    return {'parameters':[str(x) for x in values],'integer_scale':scale,
      'integer_parameters':[aa,bb,cc],'order':degree,
      'recurrence_ascending':[str(x) for x in recurrence],
      'recurrence_starts_at':max(1,len(reduced)-degree),
      'gf_variable':'Generating function of scale**N * W[N]',
      'numerator':reduced,'denominator':reduced_denominator,
      'uncancelled_numerator':numerator,'uncancelled_denominator':denominator,
      'common_factor':common,'prefix_terms_used':64,
      'basis':'Theorem K plus formal generating-function reduction; not recurrence fitting'}

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ['a','b','c']:parser.add_argument('--'+name,required=True)
    parser.add_argument('--output',type=Path)
    args=parser.parse_args();result=classify(args.a,args.b,args.c)
    text=json.dumps(result,indent=2)+'\n'
    if args.output:args.output.parent.mkdir(parents=True,exist_ok=True);args.output.write_text(text,encoding='utf-8',newline='\n')
    print(text,end='')

if __name__=='__main__':main()
