"""Komorebi P. Supplement 154. Exact finite checks, no network or dependencies."""
from fractions import Fraction as F
from math import comb,factorial
from collections import Counter
from itertools import product
import json
D=13
def mul(x,y):
    z=[0]*D
    for i,a in enumerate(x):
        if a:
            for j,b in enumerate(y[:D-i]):
                if b:z[i+j]+=a*b
    return z
def comp(x,y):
    z=[0]*D
    for a in reversed(x):
        z=mul(z,y);z[0]+=a
    return z
def power(p):return [0]+[comb(p,i) for i in range(1,D)]
def inverse(h):
    z=[0,1]+[0]*(D-2)
    for i in range(2,D):z[i]=-comp(h,z)[i]
    return z
def unitinv(g):
    z=[1]+[0]*(D-1)
    for i in range(1,D):z[i]=-mul(g,z)[i]
    return z
def recover(p,f,b):
    h=[0,1]+[0]*(D-2)
    g=[1]+[0]*(D-1)
    for n in range(1,D):
        if n>1:
            rem=comp(power(p),h)[n]-comp(h,f)[n]
            assert rem%p==0
            h[n]=F(rem,p**n-p)
        g[n]=F(mul(b,g)[n]-comp(g,f)[n],p**n-1)
    return h,g
def formal(check):
    for seed in (1,2,5):
        h=[0,1]+[(-1)**(n+seed)*(n+seed) for n in range(2,D)]
        g=[1]+[3*seed-2*n for n in range(1,D)]
        ff={};bb={}
        for p in [2,3,5,7,11]:
            f=ff[p]=comp(inverse(h),comp(power(p),h))
            b=bb[p]=mul(comp(g,f),unitinv(g))
            check('prime_residue',all((v-int(i==p))%p==0 for i,v in enumerate(f)))
            hh,gg=recover(p,f,b)
            check('strict_recovery',hh==h and gg==g)
        for p,l in product(ff,repeat=2):
            check('commuting_jets',comp(ff[p],ff[l])==comp(ff[l],ff[p]))
            check('unit_cocycle',mul(bb[p],comp(bb[l],ff[p]))==mul(bb[l],comp(bb[p],ff[l])))
    for l in [2,3,5,7,11]:
        h=[0,1,F(1,l)]+[0]*(D-3)
        for p in [2,3,5,7,11]:
            f=comp(inverse(h),comp(power(p),h))
            good=all(F(v-int(i==p)).denominator%p and F(v-int(i==p)).numerator%p==0
                     for i,v in enumerate(f))
            check('missing_prime_control',good==(p!=l))
    h=[0,1,1]+[0]*(D-3)
    g=comp(inverse(h),comp(power(3),h))
    check('inconsistent_charts',(comp(power(2),g)[2],comp(g,power(2))[2])==(3,-9))
    for t in [F(2),F(1,3),F(5,2),F(7,5),F(-2)]:
        z=t+1/t-2
        check('double_trace',z*(z+4)==t*t+1/t**2-2)
        for k in range(1,21):
            check('square_factor',(t**k+t**(-k)-2)/z==t**(1-k)*sum(t**i for i in range(k))**2)

def val(x,p):
    assert x
    def v(a):
        r=0
        while a%p==0:a//=p;r+=1
        return r
    return v(F(x).numerator)-v(F(x).denominator)
def ghost(z,p,i):
    return sum(p**j*z[j]**(p**(i-j)) for j in range(i+1))
def aw(p,ghosts):
    z=[]
    for i,w in enumerate(ghosts):
        z.append(F(w-ghost(z+[0],p,i),p**i))
    return z
def artin(p,z):
    # derivative of the ordinary Artin-Hasse power series
    E=[F(1)]
    for n in range(1,D):
        i=1;a=F()
        while i<=n:a+=E[n-i];i*=p
        E.append(a/n)
    assert all(x.denominator%p for x in E)
    out=[1]+[0]*(D-1)
    for i,a in enumerate(z):
        e=p**i
        factor=[E[j//e]*a**(j//e) if j%e==0 else 0 for j in range(D)]
        out=mul(out,factor)
    return out
def witt(check):
    samples={}
    for p,r in [(2,5),(3,4),(5,3),(7,3)]:
        c=aw(p,[1]+[0]*(r-1))
        for i,v in enumerate(c):
            check('ghost_valuation',val(v,p)==-(p**i-1)//(p-1))
        for n in range(min(p**r,300)):
            v=F(factorial(n))
            for i,b in enumerate(c):v*=b**((n//(p**i))%p)
            check('digit_units',val(v,p)==0)
        # Z/4, Z/9 and higher precision reduce the integral identities computed here.
        # X,Y are the two roots of T^2-T+1 at every prime.
        def S(k):
            return (2,1,-1,-2,-1,1)[k%6]
        ghosts=[int(p in (2,3))*(-1)]+[F(S(p**j)-1,p) for j in range(1,r)]
        z=aw(p,ghosts)
        check('integral_mixed_solution',all(x.denominator==1 for x in z))
        samples[str(p)]=[str(x) for x in z[:3]]
        for j in range(1,r):
            check('mixed_V1_ghost',S(p**j)-1==p*ghost(z,p,j))
        for shift in [-2*p,p,p*p,3*p]:
            h=aw(p,[shift]+[0]*(r-1))
            zh=aw(p,[ghosts[0]+shift]+ghosts[1:])
            check('integral_shift',all(x.denominator==1 for x in zh+h))
            check('pure_exponential',artin(p,h)==[F(shift**n,factorial(n)) for n in range(D)])
            check('artin_hasse_product',artin(p,zh)==mul(artin(p,z),artin(p,h)))
            for j in range(1,r):
                check('same_mixed_endpoints',ghost(zh,p,j)==ghost(z,p,j))
        if p==2:check('dyadic_signs',c[1]==F(-1,2) and c[2]==F(-3,8))
    # Control for accidentally using Vz rather than V(Fz).
    # At 3 take X=2, Y=-1. A putative integral witness
    # needs w_1=2 and w_2=170. These differ by 168, not in 9 Z_3.
    bad=[F(2**(3**i)-2,3) for i in (1,2)]
    check('V_instead_of_VF_control',bad==[2,170] and (bad[1]-bad[0])%9!=0)
    for a,b in product(range(9),repeat=2):
        check('impossible_3adic_ghosts',(ghost([a,b,0],3,2)-ghost([a,b,0],3,1))%9==0)
    return samples

def matrices(check):
    # Retraction of a finite split cover with signed coefficients, not a ring map.
    for mod in (4,8,9,25):
        for d in (3,4,5):
            I=[[int(i==j) for j in range(d)] for i in range(d)]
            def mult(A,B):
                return [[sum(a*b for a,b in zip(row,col))%mod for col in zip(*B)] for row in A]
            def inv(A):
                M=[r[:] for r in I]
                for i in reversed(range(d)):
                    for j in range(i+1,d):
                        M[i][j]=-sum(A[i][k]*M[k][j] for k in range(i+1,j+1))%mod
                return M
            def avg(m):
                return [[(m[0][i][j]+m[1][i][j]-m[2][i][j])%mod for j in range(d)] for i in range(d)]
            T=[[[int(i==j) if i>=j else ((i+1)*(s+1)**(j-i)+j*s*s)%mod for j in range(d)]
                for i in range(d)] for s in range(3)]
            T[0][0][1],T[0][1][2]=1,0
            T[1][0][1],T[1][1][2]=0,1
            J=lambda i,j:mult(T[i],inv(T[j]))
            C0=[avg([J(i,j) for j in range(3)]) for i in range(3)]
            C=[mult(A,inv(avg(C0))) for A in C0]
            check('normalized_projection',avg(C)==I)
            for i,j in product(range(3),repeat=2):
                check('projected_equivariance',mult(J(i,j),C[j])==C[i])
            for i,j,k in product(range(3),repeat=3):
                # two different noncommuting first-chart factors
                U,V=T[i],T[j]
                tr=lambda a,b,W:mult(mult(inv(C[b]),W),C[a])
                check('triple_transport',mult(tr(j,k,V),tr(i,j,U))==tr(i,k,mult(V,U)))
            check('noncommuting_control',any(mult(U,V)!=mult(V,U) for U in T for V in T))

def paths(check):
    for d in range(1,10):
        words=[''.join(t) for j in range(d+1) for t in product('XY',repeat=j)]
        w=('XY'*d)[:d]
        other=('YX'*d)[:d]
        seen=set()
        for v in words:
            occ={(j,j+len(v)) for j in range(d+1-len(v)) if w[j:j+len(v)]==v}
            check('path_word_kernel',bool(occ)==('XX' not in v and 'YY' not in v and v!=other))
            check('disjoint_matrix_entries',not(occ & seen))
            seen.update(occ)
        check('reverse_word_control',w!=other and other not in w)
    # Evaluate a pair of distinct conjugators in the quotient itself.
    for d in range(2,8):
        w=('XY'*d)[:d]
        for p in (2,3,5):
            def times(A,B):
                z=Counter()
                for a,x in A.items():
                    for b,y in B.items():
                        if a+b in w:z[a+b]+=x*y
                return {a:x%(p*p) for a,x in z.items() if x%(p*p)}
            xy={}
            for a,b in [('X','Y'),('Y','X')]:
                xy[a]=times(times({'':1,b:-1},{a:p+1}),{'':1,b:1})
            for j in range(1,d+1):
                for t in product('XY',repeat=j):
                    u={'':1}
                    for a in t:u=times(u,xy[a])
                    v=''.join(t)
                    check('ordered_inertia_substitution',(bool(u)==(v in w)) and
                          (not u or u[v]==pow(p+1,j,p*p)))
def unramified(check):
    # Exhaust every X modulo p^2 in a quadratic unramified ring;
    # evaluate positive ghost constraints independently through index 5.
    report={}
    for p in [2,3,5,7]:
        s,n=next((s,n) for s in range(p) for n in range(1,p)
                 if all((t*t-s*t+n)%p for t in range(p)))
        M=p**6
        def add(x,y):return ((x[0]+y[0])%M,(x[1]+y[1])%M)
        def sub(x,y):return ((x[0]-y[0])%M,(x[1]-y[1])%M)
        def mul(x,y):
            a,b=x;c,d=y
            return ((a*c-n*b*d)%M,(a*d+b*c+s*b*d)%M)
        def power(x,e):
            r=(1,0)
            while e:
                if e%2:r=mul(r,x)
                x=mul(x,x);e//=2
            return r
        def phi(x):return ((x[0]+s*x[1])%M,(-x[1])%M)
        def red(x,m):return tuple(a%m for a in x)
        def van(x,m):return red(x,m)==(0,0)
        one=(1,0);stats=Counter()
        for X in product(range(p*p),repeat=2):
            Y=sub(one,X)
            if van(X,p) or van(Y,p):continue
            xp,yp=power(X,p),power(Y,p)
            if p==2:
                # reduced delta=1 iff X^2=3 phi(X) mod 4
                pred=(van(sub(mul(X,Y),one),2) and
                      all(van(sub(power(x,2),mul((3,0),phi(x))),4) for x in [X,Y]))
            elif X[1]%p==0:pred=van(sub(add(xp,yp),one),p*p)
            else:pred=van(sub(xp,phi(X)),p*p) and van(sub(yp,phi(Y)),p*p)
            ghosts=[]
            for j in range(1,6):
                c=sub(add(xp,yp),one)
                assert van(c,p)
                ghosts.append(tuple(a//p for a in c))
                xp,yp=power(xp,p),power(yp,p)
            ok=[van(sub(ghosts[i],phi(ghosts[i-1])),p**(i+1)) for i in range(1,5)]
            check('quadratic_two_congruences',pred==all(ok[:2]))
            check('quadratic_higher_ghosts',pred==all(ok))
            stats['tested']+=1
            stats['soluble']+=int(pred)
            stats['first_pass_second_fail']+=int(ok[0] and not ok[1])
        report[str(p)]=dict(s=s,n=n,**stats)
    return report

def flag_tests(check):
    # Full alternating algebra in each length. Build the two paths before
    # projecting to the prefix module, so that composition is tested independently.
    for modulus,b1,b2 in [(8,2,3),(9,3,3),(25,5,2),(49,7,7)]:
        for d in range(2,8):
            def add(*args):
                z=Counter()
                for x in args:z.update(x)
                return {v:a%modulus for v,a in z.items() if a%modulus}
            def scale(x,c):return add({v:c*a for v,a in x.items()})
            def mul(x,y):
                z=Counter()
                for i,a in x.items():
                    for j,b in y.items():
                        if len(i+j)<=d and 'XX' not in i+j and 'YY' not in i+j:z[i+j]+=a*b
                return add(z)
            one={'':1}
            def inverse(U):
                N=add(one,scale(U,-1))
                V=one
                for _ in range(d):V=add(one,mul(N,V))
                assert mul(V,U)==one
                return V
            def op(b,s):
                u={'X':add(one,{'Y':s,'XY':1}),'Y':add(one,{'X':1,'YX':s})}
                a={l:mul(mul(inverse(u[l]),{l:b}),u[l]) for l in 'XY'}
                return a,u
            def apply(a,r):
                z={}
                for v,c in r.items():
                    t=scale(one,c)
                    for l in v:t=mul(t,a[l])
                    z=add(z,t)
                return z
            s1,u1=op(b1,1);s2,u2=op(b2,2)
            s21={l:apply(s2,s1[l]) for l in 'XY'}
            u21={l:mul(u2[l],apply(s2,u1[l])) for l in 'XY'}
            for w,Z in [(('XY'*d)[:d],'Y'),(('YX'*d)[:d],'X')]:
                def rows(s,U):
                    out=[]
                    for i in range(d+1):
                        row=mul(U,apply(s,{w[:i]:1}))
                        out.append([row.get(w[:j],0) for j in range(d+1)])
                    return out
                def times(A,B):
                    return [[sum(a*b for a,b in zip(row,col))%modulus for col in zip(*B)] for row in A]
                def rep(x):return [ [mul({w[:i]:1},x).get(w[:j],0) for j in range(d+1)] for i in range(d+1)]
                B1=rows(s1,u1[Z]);B2=rows(s2,u2[Z]);B21=rows(s21,u21[Z])
                check('flag_composition',B21==times(B1,B2))
                for s,B,b in [(s1,B1,b1),(s2,B2,b2),(s21,B21,b1*b2)]:
                    for l in 'XY':
                        check('flag_intertwining',times(rep({l:1}),B)==times(B,rep(s[l])))
                    from math import gcd
                    check('flag_row_factors',all(B[i][i]==pow(b,i,modulus)
                        and all(v==0 for v in B[i][:i])
                        and all(v%gcd(modulus,b**i)==0 for v in B[i]) for i in range(d+1)))
                if Z=='Y':
                    # Equation (13.1) in two rows, L=1+c*z. Compare the
                    # literal substitution to the ordered conjugation model.
                    def lifted(b,c,K):
                        Y=add({'Y':b},{'YXY':b*c}) if d>=3 else {'Y':b}
                        alpha={'X':{'X':b},'Y':Y}
                        inner={a:mul(mul(inverse(K),alpha[a]),K) for a in 'XY'}
                        dl=add(one,{'YX':c}) if d>=2 else one
                        actual=rows(inner,mul(inverse(dl),K))
                        predicted=[]
                        for i in range(d+1):
                            a=i//2
                            base={w[:i+2*j]:comb(a,j)*c**j*b**i for j in range(a+1) if i+2*j<=d}
                            row=mul(base,K)
                            predicted.append([row.get(w[:j],0) for j in range(d+1)])
                        check('nonlinear_word_rows',predicted==actual)
                        return alpha,actual
                    alpha,C=lifted(b1,1,u1['X'])
                    beta,E=lifted(b2,2,u2['Y'])
                    K21=mul(apply(beta,u1['X']),u2['Y'])
                    gamma={a:apply(beta,alpha[a]) for a in 'XY'}
                    rows21=[]
                    for i in range(d+1):
                        row=mul(apply(gamma,{w[:i]:1}),K21)
                        rows21.append([row.get(w[:j],0) for j in range(d+1)])
                    check('substitution_composition',rows21==times(C,E))
                ident={'X':{'X':1},'Y':{'Y':1}}
                extra=add(one,{'XY':1,'YX':1})
                check('conjugator_ambiguity',rows(ident,extra)[0][2]==1 and
                      rows(ident,one)[0][2]==0 and mul(extra,{Z:1})==mul({Z:1},extra))

def correction_tests(check):
    # Normalized lattice coefficient via the inverse-sinh expansion.
    L=[F((-1)**i*comb(2*i,i),16**i*(2*i+1)) for i in range(D)]
    C=unitinv(L)
    check('XYXY_obstruction',C[:3]==[1,F(1,24),F(-17,5760)])
    thresholds={}
    for p in (2,3,5,7,11,13,17,19,23):
        first=next(i for i,v in enumerate(C) if v.denominator%p==0)
        check('first_denominator',first==(1 if p==2 else (p-1)//2) and
              val(C[first],p)==(-3 if p==2 else -1))
        thresholds[str(p)]=[2*first,-val(C[first],p)]
    # t=h^2*z corresponds to setting R_h*u to one in the homogeneous coefficients.
    def psi(h):
        a=[2]+[0]*(D-1);b=[2,1]+[0]*(D-2)
        for _ in range(1,h):
            c=mul([2,1]+[0]*(D-2),b)
            a,b=b,[x-y for x,y in zip(c,a)]
        return [0]+b[1:]
    for h in range(2,17):
        poly=psi(h)
        z=[0,1]+[0]*(D-2)
        for i in range(2,D):z[i]=-F(comp(poly,z)[i],h*h)
        t=[0,h*h]+[0]*(D-2)
        check('inverse_trace_polynomial',comp(poly,z)==t)
        root=mul(comp(C,z),comp(L,t))
        check('determinant_correction',mul(root,root)[:D-1]==z[1:])
        check('first_winding_term',root[1]==-F(h*h-1,24))
        for p in (2,3,5,7,11,13):
            if h%p:check('integral_unit_ratio',all(F(x).denominator%p for x in root))
        if h%2:
            J=[1]+[0]*(D-1)
            for j in range(1,(h+1)//2):
                J=[x+y for x,y in zip(J,psi(j))]
                J[0]+=2
            check('odd_winding_square_root',mul(root,comp(J,z))[:D-1]==[h]+[0]*(D-2))
    return thresholds

def main():
    if not __debug__:raise RuntimeError('Assertions required')
    counts=Counter()
    def check(group,condition):
        assert condition,(group,counts[group])
        counts[group]+=1
    formal(check);samples=witt(check);matrices(check);paths(check);flag_tests(check);rings=unramified(check);thresholds=correction_tests(check)
    return dict(total=sum(counts.values()),groups=dict(sorted(counts.items())),
                degree_and_denominator_order=thresholds,quadratic_rings=rings,witness_coordinates=samples,jet_degree=D-1,run_status='completed')
if __name__=='__main__':print(json.dumps(main(),sort_keys=True,indent=2))
