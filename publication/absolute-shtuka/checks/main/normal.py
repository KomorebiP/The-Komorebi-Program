"""Komorebi P. Finite examples and obstructions from Part 7. Python standard library."""
from collections import Counter
from fractions import Fraction as F
from math import comb, factorial
from pathlib import Path
import json

def val(k,p):
    a=0
    while k%p==0:
        a+=1
        k//=p
    return a,k

def coeff(a,i):
    x=F(1)
    for j in range(i):
        x=x*(a-j)/(j+1)
    return x

def mul(f,g,n):
    return [sum(f[i]*g[j-i] for i in range(j+1)) for j in range(n)]

def div(f,g,n):
    b=[]
    for j in range(n):
        b.append((f[j]-sum(b[i]*g[j-i] for i in range(j)))/g[0])
    return b

def gs(k,q,B):
    # Sum of powers by binary splitting, with no division modulo B.
    if not k:return 0
    if k%2:return (1+q*gs(k-1,q,B))%B
    return (1+pow(q,k//2,B))*gs(k//2,q,B)%B

def P(p,i,q,B):
    return gs(p,pow(q,p**i,B),B)

def pull(p,q,k,b,hs,B):
    a,m=val(k,p)
    S=gs(k,q,B)
    c=S*b%B
    gg=[]
    for i in range(len(hs)):
        if i<a:
            D=gs(m,pow(q,p**a,B),B)
            for j in range(a):
                if j!=i:D=D*P(p,j,q,B)%B
            g=p*D*b%B
        else:
            V=gs(m,pow(q,p**(i+1),B),B)*pow(gs(m,pow(q,p**i,B),B),-1,B)%B
            g=S*V*hs[i-a]%B
        assert (P(p,i,q,B)*g-p*c)%B==0
        gg.append(g)
    return c,gg

def run():
    if not __debug__:raise RuntimeError("Use Python with assertions")
    ct=Counter()
    primes=[2,3,5,7,11,13,17,19,23,29,31]
    for a in sorted({F(x,b) for x in range(-8,9) if x for b in range(1,8)}):
        R=[coeff(a,i) for i in range(34)]
        for p in primes:
            if a.numerator%p and a.denominator%p:
                # Fraction modulo p is represented using the inverse of its denominator.
                h=a.numerator*pow(a.denominator,-1,p)%p
                for i in range(p-1):
                    assert (R[i]-comb(h,i)).numerator%p==0 and R[i].denominator%p
                    ct['primitive_coefficients']+=1
        N=14
        M=div([a]+[F(0)]*(N-1),R[1:],N)
        H=[F((-1)**i,i+1) for i in range(N)]
        for p in (2,3,5):
            # Compare with the finite removable ratio at l=p^3.
            l=p**3
            F1=[coeff(a*l,i+1) for i in range(N)]
            G1=[coeff(F(l),i+1) for i in range(N)]
            rat=div(F1,mul(G1,R[1:],N),N)
            assert mul(mul(rat,G1,N),R[1:],N)==F1
            ct['finite_cyclic_ratios']+=1
        # Compute H(R) by substitution, independently of the power rule.
        v=[F(1)]+[F(0)]*(N-1)
        L=[F(0)]*N
        for x in H:
            L=[t+x*y for t,y in zip(L,v)]
            v=mul(v,[F(0)]+R[1:],N)
        assert L==mul(M,H,N)
        ct['normalized_germs']+=1
    for p in primes:
        for j in range(2,9):
            if p>j+1 or p==2:continue
            # First ghost lambda, all later ghosts one. Work to depth 3.
            w=[pow(2,factorial(j),p**4)]
            for i in range(1,4):
                B=p**(4)
                numer=(1-sum(p**k*pow(x,p**(i-k),B) for k,x in enumerate(w)))%B
                assert numer%(p**i)==0
                w.append(numer//p**i)
                ct['stabilizing_ghost_rows']+=1
        for x in range(1,p):
            for y in range(1,p):
                assert pow(x*x*y*y,p,p)==(pow(x,p,p)*pow(y,p,p))**2%p
                ct['square_covariance']+=1
    for p in primes[:4]:
        for n in range(1,7):
            e=(p-1)*p**(n-1)
            if e>800:continue
            E=e-(p**(n-1)-1)
            for a in range(n):
                l=p**a
                r=n-a
                er=(p-1)*p**(r-1)
                Er=er-(p**(r-1)-1)
                for m in range(1,7):
                    if m%p==0:continue
                    k=l*m
                    # Valuation of ((1+u)^k-1)^Er in the truncated
                    # polynomial ring over F_p, computed from binomial coefficients.
                    lead=next(i for i in range(1,k+1) if comb(k,i)%p)
                    orders=set(range(E,e))
                    image=set(range(min(lead*Er,e),e))
                    assert image<=orders and len(orders-image)==l-1
                    assert E+len(orders-image)==lead*Er
                    ct['defect_ideal_ranks']+=1
                    for d in range(a+1):
                        # First generator at u=z=0, after Delta_n is cancelled.
                        val_at_zero=F(p**d*m,k)
                        assert (val_at_zero.denominator%p!=0)==(d>=a)
                        ct['denominator_specializations']+=1
                    # Exact integer geometric identity at a nontrivial point.
                    x=2
                    assert (x**k-1)//(x-1)*((x**(k*p**r)-1)//(x**k-1))==((x**(p**n)-1)//(x-1))*((x**(m*p**n)-1)//(x**(p**n)-1))
                    ct['level_changes']+=1
        for bpower in (2,3,5):
            B=p**bpower
            q=1+p*p
            for k in (1,2,3,p,p*p,2*p+1):
                for j in (1,p,2*p,p*p+1):
                    for b in (0,1,p,1+p):
                        t=pow(q,k*j,B*p)
                        for flip in (0,1):
                            hs=[]
                            for i in range(8):
                                f=P(p,i,t,B*p)
                                assert f%p==0 and (f//p)%p!=0
                                h=(b*pow(f//p,-1,B)+flip*(B//p))%B
                                assert (f*h-p*b)%B==0
                                hs.append(h)
                            b1,h1=pull(p,pow(q,k,B),j,b,hs,B)
                            assert pull(p,q,k,b1,h1,B)==pull(p,q,k*j,b,hs,B)
                            ct['torsion_compositions']+=1
        # Paired tangent transformations at all rows, with nonunique witnesses.
        for k in (p,p*p,2*p,3*p,1+p):
            B=p**4
            q=1+p*p
            a,m=val(k,p)
            l=p**a
            for c in (0,1,p,p+1):
                gs0=[]
                for i in range(9):
                    f=P(p,i,q,p*B)
                    gs0.append((c*pow(f//p,-1,B)+(i%p)*(B//p))%B)
                hs=[]
                for j in range(9-a):
                    i=j+a
                    Vi=gs(m,pow(q,p**(i+1),B),B)*pow(gs(m,pow(q,p**i,B),B),-1,B)%B
                    h=l*pow(Vi,-1,B)*gs0[i]%B
                    assert (P(p,j,pow(q,k,B),B)*h-p*l*c)%B==0
                    hs.append(h)
                y,gg=pull(p,q,k,l*c,hs,B)
                L=l*gs(k,q,B)
                assert y==L*c%B and gg==[L*g%B for g in gs0[:len(hs)]]
                ct['paired_tangent_tuples']+=1
        # Full mixed coefficient test on mu_p over F_p[u]/u^p, k=p.
        # s=u^(p-1) and s^2=0. Compute all binomial coefficients as
        # multiples of s and compare the product law term by term.
        c=[0,1]
        for i in range(1,p-1):c.append(-i*c[-1]*pow(i+1,-1,p)%p)
        failing=[]
        for i in range(1,p):
            for j in range(1,p):
                lhs=0
                for h in range(min(i,j)+1):
                    t=i+j-h
                    if t<p:lhs+=c[t]*comb(t,h)*comb(t-h,i-h)
                if lhs%p:failing.append((i,j))
        assert min(i+j for i,j in failing)==p and (p-1,1) in failing
        ct['first_reverse_obstructions']+=1
        # An exponent shift by 2^(n-1) cannot be seen mod 2 on the top branch.
        if p==2:
            for n in range(2,9):
                e=2**(n-1)
                assert all((comb(1+e,i)-comb(1,i))%2==0 for i in range(e))
                assert (1+e)%2**n!=1
                ct['dyadic_ambiguous_digits']+=1
    # Without s < e the natural-number defect formula is false at l=2, s=e=1.
    assert max(0,2*1-(2*(1+1)-1))+(2-1)!=2*(1-1)
    return dict(counts=dict(ct),total=sum(ct.values()),scope='Grouped finite checks only. No analytic limits or universal covering assertion.')
if __name__=='__main__':
    out=run()
    f=Path(__file__).resolve().parent/'editorial/normal.json'
    if f.exists():assert json.loads(f.read_text('utf8'))==out
    print(json.dumps(out,sort_keys=True,indent=2))
