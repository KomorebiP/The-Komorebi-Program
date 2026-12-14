"""Komorebi P. Exact finite tests for the residue of the prime primitive.
No nonstandard dependencies. All congruences use rational numbers.
"""
from fractions import Fraction as F
from math import comb, factorial as fac, gcd
from functools import lru_cache as cache
from collections import Counter
import json

@cache(None)
def B(j):
    return -sum(comb(j+1,k)*B(k) for k in range(j))/F(j+1) if j else F(1)

def vp(x,p):
    if not x:return 10**6
    def val(a):
        v=0
        while a%p==0:v+=1;a//=p
        return v
    return val(x.numerator)-val(x.denominator)

@cache(None)
def coeff(a,s):
    # Taylor coefficient of the inverse q-integer at q=1
    if s==0:return F(1,a)
    return -sum(comb(a,k+1)*coeff(a,s-k) for k in range(1,min(s,a-1)+1))/F(a)

@cache(None)
def polynomial(p,m,b,s):
    # Interpolate P_s(b+pt) in t in the ordinary monomial basis.
    d=s+m-1
    values=[a**m*coeff(a,s) for a in range(b,b+(d+2)*p,p)]
    poly=[F(0)]*(d+1)
    basis=[F(1)]
    for j in range(d+1):
        for k,v in enumerate(basis):poly[k]+=v*values[0]
        basis=[(v-j*w)/F(j+1) for v,w in zip([0]+basis,basis+[0])]
        values=[v-u for u,v in zip(values,values[1:])]
    assert values==[0]
    return poly

@cache(None)
def factor(l,s,k):
    # coefficient y^k of exp(ly)(exp(y)-1)^(s-1)
    if s:return F(sum((-1)**(s-1-a)*comb(s-1,a)*(l+a)**k for a in range(s)),fac(k))
    return sum(comb(k+1,j)*l**(k+1-j)*B(j) for j in range(k+2))/fac(k+1)

def direct(p,m,n,s):
    # Original rational generating functions, split by a=b+pt.
    # Differentiate 1/(1-exp(x)) k times at x=i*y.
    ans=F(0)
    for i in range(1,p):
        for b in range(1,p):
            if (n+i*b)%p:continue
            l=(n+i*b)//p
            for k,c in enumerate(polynomial(p,m,b,s)):
                ans+=c*((-1)**(k+1)*fac(k)*factor(l,s,k)/i**(k+1)
                        -(B(k+1)/(k+1) if not s else 0))
    return ans

def average(p,m,N):
    return sum((-1)**j*comb(m+j-1,j)*F(p)**(j-1)*B(j)*sum(F(1,i**(m+j))
               for i in range(1,p)) for j in range(N))

def trace(p,m,N,prec):
    # Exact modular power sum divided by p^N.
    mod=p**(N+prec)
    return F(sum(pow(a,-m,mod) for a in range(1,p**N) if a%p)%mod,p**N)


def pmul(x,y,d):
    z=[F(0)]*(d+1)
    for i,a in enumerate(x):
        for j,b in enumerate(y[:d+1-i]):
            z[i+j]+=a*b
    return z

def ppow(x,k,d):
    a=[F(1)]+[F(0)]*d
    for _ in range(k):a=pmul(a,x,d)
    return a

def divide(x,y,d):
    z=[]
    for j in range(d+1):
        z.append((x[j]-sum(z[j-i]*y[i] for i in range(1,j+1)))/y[0])
    return z

def quad(x):return x*x-x+1

def jet(y,a,k):
    # E^a at y in the rational model J(Z)=Z^k/R(Z)^k-1.
    # Lagrange interpolation of R^a J from orbit values.
    nodes=[y**j for j in range(2*a+1)]
    R=[quad(y),2*y-1,F(1)]
    numer=[F(0)]*(a+1)
    for v in nodes:
        s=(v**k/quad(v)**k-1)*quad(v)**a
        pol=[s]+[F(0)]*a
        for w in nodes:
            if w!=v:pol=pmul(pol,[(y-w)/(v-w),1/(v-w)],a)
        numer=[x+t for x,t in zip(numer,pol)]
    approx=divide(numer,ppow(R,a,a),a)
    actual=divide(ppow([y,F(1)],k,a),ppow(R,k,a),a)
    actual[0]-=1
    def euler(poly):
        for j in range(a):
            poly=[i*poly[i]+y*(i+1)*poly[i+1] for i in range(len(poly)-1)]
        return poly[0]
    return euler(approx)-euler(actual)

def extra(counts):
    for a in range(1,6):
        for k in range(1,a+1):
            for y in [F(2),F(3,4),F(11,7)]:
                assert jet(y,a,k)==0
                counts['interpolated_exact']+=1
        for k in range(a+1,a+4):
            for p in [2,3,5]:
                y=F(1+p**3)
                assert vp(jet(y,a,k),p)>=3*(a+1)
                counts['interpolated_congruence']+=1
            for y in [F(10**6),F(1,10**6)]:
                assert abs(jet(y,a,k))<F(1,100)
                counts['interpolated_real_end']+=1
    for p in [2,3,5,7,11,13,17,19]:
        for r in range(1,61):
            target=(0 if r%(p-1) else (1+vp(r,p) if p>2 else
                    (1 if r%2 else 2+vp(r,p))))
            e=min(vp(h**r-1,p) for h in range(2,2*p+2) if gcd(h,p)==1)
            assert e==target
            counts['denominator_exponents']+=1
    for h in range(1,10):
        for x in [F(2),F(3,2),F(4,7)]:
            z=x+1/x-2
            psi=x**h+x**(-h)-2
            deriv=h*(x**h-x**(-h))/(x-1/x)
            first=h*h*z/psi
            at_v=psi/(z*deriv)
            supplement=psi/(z*h*h)
            ans=h*(x**h+1)/(x**h-1)*(x-1)/(x+1)
            assert first/at_v*supplement==ans
            counts['unit_supplement']+=1
    # Direct finite Taylor extraction of the logarithm used for c_r.
    d=14
    for x in [F(1,2),F(2,3),F(4)]:
        zv=[F(0)]+[F(1+(-1)**i,fac(i)) for i in range(1,d+1)]
        y=[x/fac(i) for i in range(d+1)]
        def logfactor(u):
            den=u.copy();den[0]-=1
            kernel=divide(u,pmul(den,den,d),d)
            w=pmul(zv,kernel,d)
            return [sum(-ppow(w,k,d)[j]/k for k in range(1,d//2+1)) for j in range(d+1)]
        f=logfactor([x]+[F(0)]*d)
        g=logfactor(y)
        for r in range(1,d+1):
            # S_m(X)=(X d/dX)^m X/(1-X).
            sm=sum(sum((-1)**(k-i)*comb(k,i)*i**(r-1) for i in range(k+1))
                   *x**k/(1-x)**(k+1) for k in range(r))
            if r==1:sm-=1
            assert f[r]-g[r]==F(2**r-3-(-1)**r,fac(r))*sm
            counts['spectral_factor']+=1


def spatial_replay(counts):
    from forward import mat,add,mul,scale,diag,gen,spatial,qsum
    for n in [2,4,5]:
        for first in [0,1]:
            for q in [F(2,3),F(4,3)]:
                d=6
                N,M=gen(n,first)
                I=diag(n,1)
                zero=mat(n,lambda i,j:0)
                def step(x):
                    high=scale(mul(add(I,N,x-1),M),x-1)
                    return [add(add(I,N,x-1),high)]+[high]*d
                def conv(A,B):
                    ans=[]
                    for j in range(d+1):
                        t=zero
                        for i in range(j+1):t=add(t,mul(A[i],B[j-i]))
                        ans.append(t)
                    return ans
                for l,m in [(2,1),(3,1),(1,2),(1,3),(2,3)]:
                    L=[I]+[zero]*d
                    for i in range(m):
                        L=conv([scale(v,q**(-i*j)) for j,v in enumerate(step(q))],L)
                    R=[step(q**(m*l))[j//l] if j%l==0 else zero for j in range(d+1)]
                    def cyclic(A):
                        H=[I[0]]
                        for i in range(n-1):
                            H.append([sum(H[-1][k]*(A[k][j]-I[k][j]) for k in range(n)) for j in range(n)])
                        return H
                    from forward import inv
                    # e0(A-I)^i sends an endpoint step to I+the single shift.
                    # Include a commuting cubic perturbation where possible.
                    C=mat(n,lambda i,j: int(j==i)+2*int(j==i+3))
                    B=[mul(inv(cyclic(L[0])),mul(C,cyclic(R[0])))]
                    assert mul(L[0],B[0])==mul(B[0],R[0])
                    assert all(B[0][i][i]==(qsum(q,l*m)/m)**i for i in range(n))
                    for j in range(1,d+1):
                        v=q**(-m*j)
                        rhs=zero
                        for i in range(1,j+1):
                            rhs=add(rhs,mul(B[j-i],R[i]),q**(-m*(j-i)))
                            rhs=add(rhs,mul(L[i],B[j-i]),-1)
                        t=scale(rhs,1/(1-v))
                        ans=t
                        for _ in range(2*n-1):
                            t=scale(add(mul(add(L[0],I,-1),t),mul(t,add(R[0],I,-1)),-v),-1/(1-v))
                            ans=add(ans,t)
                        assert t==zero
                        B.append(ans)
                    assert conv(L,B)==conv([scale(b,q**(-m*j)) for j,b in enumerate(B)],R)
                    left=spatial(n,q,first,True,d)
                    right=spatial(n,q**(l*m),first,True,d)
                    assert conv(B,[right[j//l] if j%l==0 else zero for j in range(d+1)])==[mul(s,B[0]) for s in left]
                    counts['spatial_comparisons']+=1

def run():
    counts=Counter()
    extra(counts)
    spatial_replay(counts)
    obs=[]
    for p,N in [(2,10),(3,8),(5,6),(7,5)]:
        for m in range(2,8):
            v=average(p,m,18)
            assert vp(v-trace(p,m,N,6),p)>=4
            counts['averages']+=1
            if m%2:
                assert vp(v,p)>=6
                counts['odd_m']+=1
            elif m%(p-1)==0:
                assert vp(p*v+1,p)>=1
                counts['leading_unit']+=1
            r=m+1
            lam=-F(2**r-3-(-1)**r,fac(r))*F((-1)**m,m)*v
            if m==2:
                obs.append(dict(p=p,r=r,valuation_capped_at_4=min(4,vp(lam,p)),
                                p_times_twice_lambda_mod_p4=int((2*p*lam).numerator*
                                pow((2*p*lam).denominator,-1,p**4)%p**4)))
            for n in (0,1,-1,p,p+1,2*p+3):
                expected=F((-n)**m,m)*v-F(1-p**(m-1),m)*B(m) if n%p else F(0)
                terms=[direct(p,m,n,s) for s in range(19)]
                assert vp(sum(terms)-expected,p)>=6,(p,m,n,vp(sum(terms)-expected,p))
                assert min(vp(z,p) for z in terms[-3:])>=6
                counts['residue_cutoffs']+=1
    return dict(counts=dict(counts),total=sum(counts.values()),cubic=obs)
if __name__=='__main__':print(json.dumps(run(),sort_keys=True,indent=2))
