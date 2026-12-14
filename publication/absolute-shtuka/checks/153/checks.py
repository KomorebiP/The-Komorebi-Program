"""Komorebi P. Checkpoint 153. Offline finite controls, Python 3.12+."""
from fractions import Fraction as F
from math import factorial as fac, comb
from functools import cache
from collections import Counter
import json

@cache
def gauss(n,k,q):
    if not 0<=k<=n:return F(0)
    if k==0 or k==n:return F(1)
    return gauss(n-1,k-1,q)+q**k*gauss(n-1,k,q)
def lead(n,q):
    if n==0:return F(1)
    return (-1)**n*q**(-(n*(n-1)//2))*gauss(2*n-1,n-1,q)
def delta(z):return z+1/z-2

def returns(t):
    for q in (F(2),F(3,4),F(7,3)):
        for n in range(1,16):
            z=delta(q**n)
            u=F(1)
            for i in range(1,n+1):
                u*= (delta(q**(i-1))-z)/delta(q**i)
            assert u==lead(n,q) and (delta(q**n)-z)*u==0
            assert gauss(2*n,n,q)==(-1)**n*(1+q**n)*q**(n*(n-1)//2)*u
            t['step_and_centering']+=1
            for p in (2,3,5,7):
                if n%p:continue
                actual=F(1)
                for i in range(1,n):
                    if i%p:actual*=1-z/delta(q**i)
                assert actual==u/lead(n//p,q**p)
                t['prime_products']+=1
            for h in (1,2,3,5):
                psi=delta(q**(n*h))
                row0=h**2*z/psi
                actual=row0
                for i in range(1,n):
                    actual*=(1-z/delta(q**i))/(1-psi/delta(q**(i*h)))
                assert actual*psi/(z*h**2)==u/lead(n,q**h)
                if h>1 and n>1:assert actual!=u/lead(n,q**h)
                t['windings_with_supplement']+=1

def val(x,p):
    if not x:return 10**7
    def f(a):
        j=0
        while a%p==0:j+=1;a//=p
        return j
    return f(x.numerator)-f(x.denominator)
@cache
def bern(j):
    return F(1) if not j else -sum(comb(j+1,k)*bern(k) for k in range(j))/F(j+1)
@cache
def avg(p,m):
    return sum(F(p)**(j-1)*(-1)**j*comb(m+j-1,j)*bern(j)
               *sum(F(1,i**(m+j)) for i in range(1,p)) for j in range(32))
def b(n):return comb(2*n,n)
def factorials(t):
    table=[]
    for p,amax in ((2,7),(3,5),(5,3),(7,3)):
        for a in range(1,amax+1):
            for m in (1,p+1):
                n=m*p**a
                u=F(b(n),b(n//p))-1
                assert val(u,p)>=a
                # Direct p-adic logarithm from the exact quotient, finite truncation
                log=sum((-1)**(i+1)*u**i/i for i in range(1,41))
                series=sum(-F(2**r-2,r*(r-1))*avg(p,r-1)*n**r for r in range(3,28,2))
                assert val(log-series,p)>=14,(p,n,val(log-series,p))
                t['factorial_log_mod_p14']+=1
                if p in (2,3):
                    assert val(log,p)==3*a-1
                    if p==3 or a>=2:assert val(u,p)==3*a-1
                    else: assert val(u,p)==1
                    t['exact_cubic_orders']+=1
                if m==1:table.append([p,n,val(u,p),val(log,p)])
    return table

def witness(p,s,t):
    # Two independent inputs. Work first over the rationals with
    # x_i^p=y_i^p=0. Extract the Witt addition polynomials before reduction.
    zero=(0,)*(2*s)
    one={zero:F(1)}
    def gen(j):
        return {tuple(int(i==j) for i in range(2*s)):F(1)}
    def add(x,y,scale=F(1)):
        z=x.copy()
        for a,b in y.items():z[a]=z.get(a,0)+b*scale
        return {a:b for a,b in z.items() if b}
    def mul(x,y):
        z={}
        for u,c in x.items():
            for v,d in y.items():
                a=tuple(i+j for i,j in zip(u,v))
                if max(a)<p:z[a]=z.get(a,0)+c*d
        return {a:b for a,b in z.items() if b}
    def power(x,n):
        y=one
        for _ in range(n):
            y=mul(y,x)
            if not y:break
        return y
    X=[gen(i) for i in range(s)]
    Y=[gen(i+s) for i in range(s)]
    Z=[]
    for j in range(s):
        z=add(X[j],Y[j])
        for k in range(j):
            z=add(z,power(Z[k],p**(j-k)),-F(1,p**(j-k)))
        assert all(c.denominator==1 for c in z.values())
        Z.append(z)
    def digit(P,n):
        x=one
        for j in range(s):
            d=n%p;n//=p
            x={a:b/fac(d) for a,b in mul(x,power(P[j],d)).items()}
        return x
    for n in range(p**s):
        actual=digit(Z,n)
        target={}
        for i in range(n+1):
            target=add(target,mul(digit(X,i),digit(Y,n-i)))
        assert all(val(v,p)>0 for v in add(actual,target,-1).values())
        t['universal_slot_convolution']+=1
    assert p**(s-1)<p**s

def real(t):
    from math import prod
    for n in range(41):
        assert prod(F(4*k+2,k+1) for k in range(n))==sum(comb(n,k)**2 for k in range(n+1))==b(n)
        t['moments']+=1
    for r in range(2,51):
        u=F((-1)**r*(2**r-2),r)
        v=F(0) if r%2 else 2*u/(2-2**r)
        assert u+v==F((-1)**r*(2**r-3-(-1)**r),r)
        t['reflection']+=1


def jet_characters(t):
    # Enumerate weights before evaluating q, including repeated indices on the dual.
    from itertools import combinations, combinations_with_replacement
    for n in range(1,9):
        w=range(n)
        D=range(1-n,n)
        top=Counter(sum(idx) for idx in combinations(D,n-1))
        for j in range(0,n+1):
            ext=Counter(sum(idx) for idx in combinations(w,j))
            sym=Counter(-sum(idx) for idx in combinations_with_replacement(w,j))
            product=Counter()
            for a,c in ext.items():
                for b0,d in sym.items():product[a+b0]+=c*d
            assert product==Counter({-a:c for a,c in product.items()})
            if j==n: assert product==top
            for q in (F(2),F(3,4),F(5,2)):
                trace=(-1)**j*sum(c*q**a for a,c in product.items())
                value=F(1)
                for l in range(j):value*=(delta(q**l)-delta(q**n))/delta(q**(l+1))
                assert trace==value
                t['ordinary_jet_characters']+=1

def main():
    if not __debug__:raise RuntimeError('Assertions required')
    t=Counter()
    jet_characters(t)
    returns(t)
    real(t)
    for p,s in ((2,4),(3,3),(5,2),(7,2)):witness(p,s,t)
    rows=factorials(t)
    return dict(counts=dict(t),total=sum(t.values()),columns=['p','n','v(quotient-1)','v(log truncation)'],rows=rows)
if __name__=='__main__':print(json.dumps(main(),indent=2,sort_keys=True))
