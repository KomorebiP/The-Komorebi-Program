"""Komorebi P. Exact finite controls for Part 8. Python standard library."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import factorial
from pathlib import Path
import json

def mat(n,f):
    return [[F(f(i,j)) for j in range(n)] for i in range(n)]
def diag(n,t):
    return mat(n,lambda i,j:t**i if i==j else 0)
def add(a,b,s=1):
    return [[x+s*y for x,y in zip(row,col)] for row,col in zip(a,b)]
def scale(a,x):
    return [[v*x for v in row] for row in a]
def mul(a,b):
    n=len(a)
    c=mat(n,lambda i,j:0)
    for i,row in enumerate(a):
        for k,x in enumerate(row):
            if x:
                for j,y in enumerate(b[k]):
                    if y:c[i][j]+=x*y
    return c
def prod(*args):
    x=args[0]
    for y in args[1:]: x=mul(x,y)
    return x
def inv(a):
    n=len(a)
    b=diag(n,F(1))
    for i in reversed(range(n)):
        for j in range(i,n):
            b[i][j]=(b[i][j]-sum(a[i][h]*b[h][j] for h in range(i+1,j+1)))/a[i][i]
    assert mul(a,b)==diag(n,F(1))
    return b
def qsum(q,n):
    return sum(q**j for j in range(n))
def polys(a,b):
    return [sum(a[k]*b[i-k] for k in range(i+1)) for i in range(len(a))]
def rows(n,h,t):
    # F(z) goes to F(h(z)) diag(1,t).
    a=mat(n,lambda i,j:0)
    v=[F(1)]+[F(0)]*(len(h)-1)
    for i in range(n):
        for j in range(i%2,n,2):a[i][j]=v[j//2]*(t if i%2 else 1)
        if i%2:v=polys(v,h)
    return a
def flat(n,t):
    return rows(n,[F(0)]+[2*t**(2*j)/factorial(2*j) for j in range(1,n//2+1)],t)
def unit(n,m):
    a=F(m*m)
    b=a*(a-1)/12
    c=a*(a-1)*(a-4)/360
    return rows(n,[0,1/a,-b/a**3,2*b*b/a**5-c/a**4],1/F(m))
def gen(n,yfirst):
    return [mat(n,lambda i,j: int(j==i+1 and (i+yfirst)%2==r)) for r in (0,1)]
def spatial(n,q,yfirst,at_inf,count):
    N,M=gen(n,yfirst)
    J=add(M,mul(N,M),q-1)
    B=add(N,J) if at_inf else N
    E=scale(J,1 if at_inf else -1)
    I=diag(n,1)
    A=add(I,B,q-1)
    T=[I]
    sm=I
    for j in range(1,count+1):
        v=q**(-j if at_inf else j)
        den=-qsum(1/q,j)/q if at_inf else qsum(q,j)
        x=mat(n,lambda i,k:0)
        low=mul(E,sm)
        for gap in range(1,n):
            for i in range(n-gap):
                k=i+gap
                x[i][k]=(sum(B[i][h]*x[h][k]-v*x[i][h]*B[h][k] for h in range(i,k+1))+low[i][k])/den
        assert add(mul(A,x),low,q-1)==scale(mul(x,A),v)
        if q==1:
            assert scale(x,den)==add(add(mul(B,x),mul(x,B),-1),low)
        sm=add(sm,x)
        T.append(x)
    return T
def shear(q,j,r):
    y=q**j
    return -(y/(y-1)**2)**r*(y+1)/(y-1)
def run():
    if not __debug__:raise RuntimeError("Enable assertions")
    ntests=Counter()
    for mod in (2,3,4):
        for d,x,y,h,k,a,b in product(range(mod),repeat=7):
            def inc(x,h,y,k):return (x*k+y*h+d*h*k)%mod
            r=inc(x,h,y,k)
            assert (x*y+d*r-(x+d*h)*(y+d*k))%mod==0
            assert inc(x,h+a,y,k+b)==(r+inc(x+d*h,a,y+d*k,b))%mod
            ntests['quotient_tuples']+=1
    for n in (2,3,4,6,8):
        for q,side,yfirst in product((F(2,3),F(1),F(3,2)),(False,True),(0,1)):
            S=spatial(n,q,yfirst,side,9)
            ntests['spatial_rows_by_mode']+=len(S)-1
            if n>=3 and not side and not yfirst:
                for j in range(1,10):
                    assert S[j][0][2]==-q**j/qsum(q,j)**2
                    ntests['mixed_XY']+=1
        for m in (1,2,3,5,7):
            for t in (F(-3,4),F(1,4),F(2,3)):
                R=flat(n,t)
                assert mul(unit(n,m),flat(n,m*t))==R
                assert mul(R,diag(n,m))==flat(n,m*t)
                N,_=gen(n,0)
                assert mul(N,R)==scale(mul(R,N),t)
                ntests['row_linearizations']+=1
    for p in (2,3,5):
        for q in (F(2),F(3,2),F(2,3)):
            for r in (1,2,3):
                for length in (2,5,11):
                    direct=sum(shear(q,i,r) for i in range(1,p*length+1) if i%p)
                    full=sum(shear(q,i,r) for i in range(1,p*length+1))
                    sub=sum(shear(q**p,i,r) for i in range(1,length+1))
                    assert direct==full-sub
                    assert direct==-sum(shear(1/q,i,r) for i in range(1,p*length+1) if i%p)
                    ntests['finite_prime_shears']+=1
    # Direct first jet of the rational comparison. In this degree multiplication
    # in the z variable adds the coefficients. Differentiate in Z at 1.
    for q,p,length in product((F(2),F(1,2),F(3,2)),(2,3,5),(1,2,4,8)):
        y=q**(p*length)
        w=y/(y+(y-1)**2)
        coeff=der=0
        for j in range(p*length):
            if not j%p:continue
            v=q**j
            coeff-=v/(v-1)**2
            der+=v*(v+1)/(v-1)**3
        joint=w*coeff/(y-1)-(1-w)*der
        assert joint*(y+(y-1)**2)*(y-1)==y*coeff-(y-1)**3*der
        assert -der==sum(shear(q,j,1) for j in range(1,p*length) if j%p)
        assert (1/y)/(1/y+(1/y-1)**2)==w
        ntests['rational_jet']+=1
    # A truncated confluence check on the scaled coefficients, including u=0.
    for q,j,r in product((F(1),F(4,3),F(3,4)),range(1,15),(1,2,3)):
        a=-q**(j*r)*(q**j+1)/qsum(q,j)**(2*r+1)
        if q==1:assert a==F(-2,j**(2*r+1))
        else:assert a==(q-1)**(2*r+1)*shear(q,j,r)
        ntests['scaled_odd_terms']+=1
    # Rational models of the spectral frame with a free time parameter.
    n=6
    for p,m in ((3,2),(5,2),(3,5)):
        def frame(q,t):
            L=diag(n,1)
            for i in range(0,n,2):
                for r in range(1,(n-i)//2):
                    L[i][i+2*r+1]=sum(shear(q,j,r) for j in range(1,5))
            return prod(diag(n,1/(q-1)),L,flat(n,t))
        for q,t in ((F(2),F(2,3)),(F(2,3),F(-1,2))):
            U=frame(q,t)
            V=frame(q**p,p*t)
            Z=frame(q**m,m*t)
            Y=frame(q**(p*m),p*m*t)
            C=prod(U,diag(n,p),inv(V))
            W=mul(U,inv(V))
            assert mul(C,mul(V,inv(Y)))==prod(U,inv(Z),Z,diag(n,p),inv(Y))
            E=mul(C,inv(W))
            I=diag(n,1)
            for i in range(n):
                proj=I
                for j in range(n):
                    if j!=i:proj=mul(proj,scale(add(E,I,-p**j),F(1,p**i-p**j)))
                assert mul(proj,U)==mul(U,mat(n,lambda h,k:int(h==k==i)))
                ntests['eigenprojectors']+=1
            bad=[row[:] for row in W]
            bad[0][1]+=1
            assert mul(C,inv(bad))!=E
            ntests['changed_unit_branch']+=1
    def gauge(u):
        T=diag(3,1)
        T[0][2]=-u*u/12
        T[1][2]=-u/2
        return T
    for q,h,p in product((F(1),F(2),F(5,4),F(3,5),F(4)),range(1,10),(2,3,5,7)):
        if h%p==0:continue
        u=q-1
        R=qsum(q,h)/h
        P=qsum(q,p)
        U=gauge(u)
        W=diag(3,R)
        W[1][2]=u*R**2*(h-1)/2
        W[0][2]=(u*R)**2*(h*h-1)/12
        assert mul(W,gauge(q**h-1))==mul(U,diag(3,R))
        assert mul(diag(3,P),gauge(q**p-1))==mul(U,diag(3,P))
        step=diag(3,1)
        step[0][1]=step[1][2]=u
        step[0][2]=u**2
        jout=[row[:] for row in step]
        jout[0][2]=u**2/2
        assert mul(step,U)==mul(U,jout)
        ntests['arithmetic_infinity_tuples']+=1
    for u in map(F,range(-5,6)):
        T=diag(3,1)
        T[2][2]=2
        P0=diag(3,1)
        P0[2][2]=12
        P1=prod(inv(T),inv(gauge(u)),P0)
        assert P1==[[1,0,u*u],[0,1,6*u],[0,0,6]]
        for P,m in ((P0,12),(P1,6)):
            Q=scale(inv(P),m)
            assert all(x.denominator==1 for a in Q for x in a)
            assert mul(P,Q)==mul(Q,P)==scale(diag(3,1),m)
            ntests['span_numerators']+=1
        for f in (0,1,3,-2):
            a=diag(3,1)
            a[0][1]=u
            a[0][2]=u*u*f
            a[1][2]=u*f
            cap=prod(inv(P0),a,P0)
            b=prod(inv(T),inv(gauge(u)),a,gauge(u),T)
            assert b[0][2]==u*u*(2*f-1) and mul(b,P1)==mul(P1,cap)
            ntests['span_steps']+=1
    for n in range(2,10):
        for u in map(F,(-3,-1,1,2,5)):
            for seed in (0,1,2):
                I=diag(n,1)
                A=mat(n,lambda i,j:1 if i==j else
                      (u if j==i+1 else (u*((seed+i+3*j)%7-3) if j>i else 0)))
                log=mat(n,lambda i,j:0)
                power=I
                for j in range(1,n):
                    power=mul(power,add(A,I,-1))
                    log=add(log,power,F((-1)**(j-1),j)/u)
                power=I
                H=[]
                for j in range(n):
                    H.append(power[0])
                    power=mul(power,log)
                T=mat(n,lambda i,j:factorial(i) if i==j else 0)
                R=mul(inv(H),T)
                V=scale(inv(R),factorial(n-1))
                assert all(x.denominator==1 for U in [R,V] for row in U for x in row)
                from math import comb
                assert prod(inv(R),A,R)==mat(n,lambda i,j:comb(j,i)*u**(j-i) if j>=i else 0)
                ntests['factorial_endpoints']+=1
    return dict(counts=dict(ntests),total=sum(ntests.values()),scope='Exact finite algebra. The time parameters in matrix tests are rational indeterminates specialized independently of the base. No numerical limit is evidence of convergence.')
if __name__=='__main__':
    out=run()
    p=Path(__file__).resolve().parent/'editorial/forward.json'
    if p.exists():assert out==json.loads(p.read_text('utf8'))
    print(json.dumps(out,sort_keys=True,indent=2))
