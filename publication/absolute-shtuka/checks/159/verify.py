"""Exact controls for Supplement 155, sections 24 through 27. Komorebi P."""
import json
import re
import sys
from fractions import Fraction as F
from pathlib import Path
from math import comb
from collections import defaultdict

ROOT = Path(__file__).resolve().parents[2]


class Poly(dict):
    """Laurent polynomials in c, ordinary in X and alpha. Integer coefficients."""
    def __init__(self, terms):
        if isinstance(terms, int):
            terms = {(0,0,0): terms}
        super().__init__((k,v) for k,v in terms.items() if v)

    def __add__(self, other):
        out = defaultdict(int, self)
        for k,v in Poly(other).items():
            out[k] += v
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k:-v for k,v in self.items()})

    def __sub__(self, other):
        return self+(-other)

    def __rsub__(self, other):
        return (-self)+other

    def __mul__(self, other):
        out = defaultdict(int)
        for (r,j,a),v in self.items():
            for (s,k,b),w in Poly(other).items():
                out[r+s,j+k,a+b] += v*w
        return Poly(out)

    __rmul__ = __mul__

    def __pow__(self, n):
        assert n >= 0
        ans = Poly(1)
        for _ in range(n):
            ans = ans*self
        return ans


c, X, A = [Poly({k:1}) for k in [(1,0,0),(0,1,0),(0,0,1)]]
t = Poly({(-1,0,0):1})
R = X-1
f = t*X*R + X*R**3
h = t**3*(X**4+X**2)+t**2*(X**8+X**2)+t*(X**6+X**2)+X**8+X**6+X**4+X**2


def digits():
    a = X*R*(X**2+R**2)
    b = X*R**3
    ap = (X*R)**2*(X**4+R**4)
    bp = X**2*R**6
    # Numerator of (F(phi)-F^2)/2 modulo four.
    n = -ap*(t**2-2*t**3)-bp-(a*t+b)**2
    assert all(v%4 == 0 for v in (n-2*h).values())
    assert all(v%2 == 0 for v in (-a*t-b-f).values())


def scores(val):
    # First expand all powers of alpha, then perform exact monic division.
    a = val*c**4
    while any(k[2] > 1 for k in a):
        k = max(a,key=lambda u:u[2])
        coeff = a.pop(k)
        a = a + Poly({(k[0],k[1],k[2]-2):coeff})*(f-A)
    assert min(k[0] for k in a)>=0 and max(k[1] for k in a)<=64
    low = (c+1)**8+1-c**8
    while any(k[0]>=8 for k in a):
        k = max(a)
        v = a.pop(k)
        a = a-Poly({(k[0]-8,k[1],k[2]):v})*low
    def twice(k):
        r,j,b = k
        v = abs(a[k])
        return 2*(r+8*((v & -v).bit_length()-1)-4)-b
    m = min(map(twice,a))
    return [m,sorted(k[1] for k in a if twice(k)==m)]


def quartic():
    src = (ROOT/'paper/s155/eight.tex').read_text(encoding='utf8')
    rows = src.split('\\midrule')[1].split('\\bottomrule')[0].strip().splitlines()
    G,B0,B1 = cols = [Poly(0) for _ in range(3)]
    for row in rows:
        k,*parts = row.strip().rstrip('\\').split('&')
        assert len(parts)==3
        for dest,part in zip(cols,parts):
            if part=='--':
                continue
            for j in part.split(','):
                key = (int(k),int(j),0)
                assert key not in dest
                dest[key]=1
    D = B0+B1*A
    star = B0-B1*(1+A)
    lhs = (1+c)**4 * D
    rhs = star*(1+2*A)
    vals = [scores(X**16-R**16-G**2*(1+4*f)),
            scores(G*(1+2*A)-D**2*(1+4*(h+f*A))),
            scores(lhs-rhs),scores(-lhs-rhs)]
    assert [s[0] for s in vals]==[50,33,18,16],vals
    assert vals[1][1]==[1,3]
    return dict(terms=list(map(len,cols)),twice_minima_and_X_powers=vals)


def product(a,b):
    return [[sum(x*y for x,y in zip(r,col)) for col in zip(*b)] for r in a]


def plus(a,b,k=1):
    return [[x+k*y for x,y in zip(r,s)] for r,s in zip(a,b)]


def braid(T):
    ts=[T,1/T,T,1/T]
    I = [[int(i==j) for j in range(3)] for i in range(3)]
    J = [[0,1,0],[0,0,0],[0,1,0]]
    def twist(l,r):
        M=[row[:] for row in I]
        total=F(1)
        for t0 in ts[l:r]:
            total*=t0
        m=F(1)
        for j in range(l+1,r):
            m*=ts[j-1]
            M[j-1][j-1]=total
            if l:
                M[j-1][l-1]=m-total
            if r<4:
                M[j-1][r-1]=1-m
        return M
    A,B,C,L,R=[twist(*v) for v in [(0,2),(1,3),(2,4),(0,3),(1,4)]]
    d=T-1
    z=d*(1-1/T)
    for x,y,m,u,v in [(L,C,-z,1/T,1),(A,R,d*d,1,T)]:
        assert product(x,y)==product(plus(I,J,m),product(y,x))
        assert product(x,J)==plus([[0]*3]*3,product(J,x),u)
        assert product(y,J)==plus([[0]*3]*3,product(J,y),v)
    x,y=plus(A,I,-1),plus(B,I,-1)
    assert product(x,x)==product(y,y)==[[0]*3]*3
    assert product(x,y)[0]==[z,0,-z]
    assert product(product(x,y),x)==plus([[0]*3]*3,x,z)


def moments():
    checks=0
    for a in range(1,65):
        for m in range(1,33):
            W=lambda i,r:comb(i+r,2*r)+comb(i+r-1,2*r)
            assert W(a+1,m)-2*W(a,m)+W(a-1,m)==(2 if m==1 else W(a,m-1))
            checks+=1
    return checks


def main():
    if not __debug__:
        raise SystemExit('Run Python with assertions enabled.')
    digits()
    for i in range(2,19):
        braid(F(i))
    data = dict(quartic=quartic(), moment_recurrences=moments(),
                braid_arguments=list(range(2,19)),witt_polynomials=True)
    txt=json.dumps(data,indent=2,sort_keys=True)+'\n'
    if len(sys.argv)>1:
        Path(sys.argv[1]).write_bytes(txt.encode())
    else:
        print(txt,end='')


if __name__=='__main__':
    main()
