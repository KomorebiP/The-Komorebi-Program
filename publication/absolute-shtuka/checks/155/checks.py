"""Komorebi P. Exact finite controls for Supplement 155. Standard library only."""
from fractions import Fraction as F
from collections import Counter
from itertools import product
from math import comb, factorial
import json

# Binary series, bit i = coefficient of X^i in characteristic two.
def prod(a,b,prec):
    mask=(1<<prec)-1
    a&=mask;b&=mask
    if b.bit_count()>a.bit_count():a,b=b,a
    val=0
    while b:
        val ^= a<<((b&-b).bit_length()-1)
        b&=b-1
    return val&mask
def inv(a,prec):
    assert a&1
    v=1
    den=a
    while den!=1:
        j=((den^1)&-(den^1)).bit_length()-1
        v^=v<<j
        den^=den<<j
        den&=(1<<prec)-1
    v&=(1<<prec)-1
    assert prod(a,v,prec)==1
    return v
def powf(a,n,prec):
    if n<0:return powf(inv(a,prec),-n,prec)
    v=1
    while n:
        if n&1:v=prod(a,v,prec)
        a=prod(a,a,prec);n//=2
    return v
def subf(a,b,prec):
    v=0
    for i in reversed(range(a.bit_length())):v=prod(v,b,prec)^((a>>i)&1)
    return v
def psi(h):
    a,b=0,2
    for _ in range(1,h):a,b=b,(b<<1)^a
    return b
def dihedral(h,prec):
    # Direct first row via the companion recurrence, no additive square root.
    m=((h if h%4==1 else -h)-1)//2
    ap,an,bp,bn=1,3,0,1
    if m<0:
        an,bn=1,1
    for _ in range(abs(m)):
        ap,an,bp,bn=an,(an<<1)^ap,bn,(bn<<1)^bp
    return prod(bp,inv(ap,prec),prec)
def factor(j,h,d,B):
    # L_h(q^j,z) from the regular divided difference
    q=powf(3,j,B);t=q^inv(q,B)
    coeff=psi(h)
    powers=[1]
    for _ in range(h):powers.append(prod(powers[-1],t,B))
    den=[]
    for k in range(min(h,d+1)):
        x=0
        for i in range(k+1,h+1):
            if (coeff>>i)&1:x^=powers[i-1-k]
        den.append(x)
    rec=inv(den[0],B); out=[1]
    for k in range(1,d+1):
        a=0
        for l in range(1,min(len(den),k+1)):a^=prod(den[l],out[k-l],B)
        out.append(prod(rec,a,B))
    return out
def bin_products(check):
    proof=[]
    for h in (1,3,5,7,9,11,13,15,17,21,31):
        D=36
        g=psi(h)
        C=(inv(g>>1,D+1)^1)>>1
        r=dihedral(h,D)
        check('dihedral_additive_equation',r^prod(r,r,D)==C)
        check('inverse_winding',subf(r,psi(pow(h,-1,128)),D)==dihedral(pow(h,-1,128),D))
        for N in [4,8,16,32,64]:
            B=N+N//4
            d=min(18,N//2-1)
            M=[1]+[0]*d
            for j in range(N):
                f=factor(j,h,d,B)
                for l in range(d,0,-1):
                    for k in range(1,l+1):M[l]^=prod(f[k],M[l-k],B)
            for j in range(1,d+1):
                check('winding_full_product',M[j]==((r>>j)&1)<<N)
            if h==3:proof.append([N,d,hex(sum((c>>N)<<i for i,c in enumerate(M[1:],1)))])
    for N in [4,8,16,32,64,128]:
        d=N//2-1
        B=2*N+N//2
        M=[1]+[0]*d
        for j in range(N):
            q=powf(3,2*j+1,B+1)
            A=prod(q,powf((q^1)>>1,-2,B),B)
            for l in range(d,0,-1):M[l]^=prod(A,M[l-1],B)
        for j in range(1,d+1):check('prime_full_product',M[j]==0)
    return proof

def complex_controls(check):
    # Formal composition in Q: A(s) = 2*sinh(sqrt(s)/2)/sqrt(s)
    def multiply(x,y):
        return [sum(x[i]*y[j-i] for i in range(j+1)) for j in range(len(x))]
    def subst(x,y):
        v=[0]*len(x)
        for a in reversed(x):
            v=multiply(v,y);v[0]+=a
        return v
    J=12
    A=[F(1,4**i*factorial(2*i+1)) for i in range(J)]
    lattice=[F((-1)**i*comb(2*i,i),16**i*(2*i+1)) for i in range(J)]
    ell=[0]+multiply(lattice,lattice)[:-1]
    reciprocal=subst(A,ell)
    check('real_inverse',multiply(reciprocal,lattice)==[1]+[0]*(J-1))
    check('word_trace_distinction',A[2]==F(1,1920) and reciprocal[2]==-F(17,5760))
    for a in [F(1,h) for h in range(1,18)]+[F(h) for h in range(1,18)]:
        e=[a*a*s for s in ell]
        pull=subst(A,e)
        scaled=multiply(pull,lattice)
        pseries=multiply(e,multiply(pull,pull))
        check('metric_ratio',multiply(scaled,reciprocal)==subst(reciprocal,pseries))
        check('normal_linear_coefficient',scaled[1]==(a*a-1)/24)
    for n in range(1,40):
        check('trace_recurrence_degree',psi(n).bit_length()==n+1)

def word_controls(check):
    # Prefix multiplication modulo four and the two sheets of w^4=1+t.
    for L in range(1,8):
        for letters in product('xXyY',repeat=L):
            u=sum((1 if a=='x' else -1 if a=='X' else 0) for a in letters)
            v=sum((1 if a=='y' else -1 if a=='Y' else 0) for a in letters)
            if u or v:continue
            # 1, X, XY, XYX are the four first-row entries.
            row=[1,0,0,0];sheet=0;shift=0
            for a in letters:
                k=1 if a.islower() else -1
                for i in range(3,0,-1):
                    if a.lower()==('x' if i%2 else 'y'):
                        row[i]=(row[i]+k*row[i-1])%4
            for a in reversed(letters):
                if a.lower()=='x':sheet^=1
                elif sheet:shift+=1 if a=='y' else -1
            check('Kummer_closed_words',row[3]==(-shift)%4)
    for h in range(1,256,2):
        k=((h if h%4==1 else -h)-1)//2
        q=dihedral(h,128)
        check('delay',q==0 if k==0 else (q&-q).bit_length()==(abs(k)&-abs(k)))
    for a,b in product([1,3,5,7,9,11,13,15],repeat=2):
        ra=dihedral(a,48);rb=dihedral(b,48)
        check('shear_cocycle',dihedral(a*b,48)==(rb^subf(ra,psi(b),48)))
    for j in range(64):
        A,B=1,1
        for _ in range(j):A,B=B,(B<<1)^A
        check('fifth_word_mask',((A>>1)&1)==int(j%4 in (2,3)))
    for k in (1,3):
        for l in (0,2):
            check('commuting_powers_fail',(2*k+124*l)%4==2)

from math import comb,factorial
def c(v,N=15):
 if v%2==0:return [0]*N
 out=[v%4]
 for i in range(1,N):out.append(-v*sum(comb(v,j+1)*out[i-j] for j in range(1,i+1))%4)
 return out

from math import comb
def red(f):
 a=f+[0]*max(0,8-len(f))
 for j in reversed(range(8,len(a))):
  h=a[j]
  for i in range(8):a[j-8+i]-=h*(comb(8,i)+(i==0))
 return a[:8]
def mul(*args):
 a=[1]
 for b in args:
  if type(b)==int:b=[b]
  c=[0]*(len(a)+len(b)-1)
  for i,x in enumerate(a):
   for j,y in enumerate(b):c[i+j]+=x*y
  a=red(c)
 return a
def add(*args):
 r=[0]*8
 for a in args:r=[x+y for x,y in zip(r,red(a if type(a)==list else [a]))]
 return r
def sub(a,b):return add(a,mul(-1,b))
def power(a,j):return mul(*([a]*j))
def val(a):return min([8*((x&-x).bit_length()-1)+i for i,x in enumerate(red(a)) if x]+[999])
pi=[0,1];zeta=[1,1];root=add(power(zeta,2),power(zeta,14))
def G(t):return add(*[power(t,i) for i in [2,3,5,8]])
def report(h,k,sgn=-1):
 y=sub(power(zeta,h%16),1)
 eta=((h*h-1)//8*3)%4

 N=sub(mul(power(zeta,4*k),G(pi)),G(y))
 residual=add(mul(power(pi,2),power(y,3),add(mul(pi,N),mul(add(mul(eta-sgn*k,pi),2*eta),G(y)))),
 mul(2,G(y),sub(mul(power(pi,3),add(1,y)),mul(power(y,3),zeta))))
 return (h,k,eta,val(N)-2,val(residual), residual)

def sixteen(check):
    # Verify the polynomial certificate before projecting to the residue field.
    G0=G(pi)
    polynomial=sub(mul(power(pi,5),root),mul([4,0,0,0,4,1],G0,G0))
    check('level16_value',val(polynomial)==26)
    check('level16_remainder',polynomial==[173264,577984,2037880,3486704,3707416,2329272,821688,119592])
    check('cyclotomic_relation',power(zeta,8)==red([-1]))
    rows=[]
    for h in range(1,16,2):
        for k in range(4):
            if k%2!=(h*h-1)//8%2:continue
            hh,kk,eta,v,r,coeff=report(h,k)
            check('cyclotomic_Kummer_sign',v>=6 and r>16)
            rows.append([h,k,eta,(v if v<990 else 'infinite'),(r if r<990 else 'infinite')])
    check('opposite_sign_fails',report(5,1,1)[4]==16)
    # The product of the two classes of punctures at level 16.
    V=power(zeta,2);I=power(zeta,4)
    check('cover_square_class',mul(2,root,add(V,1),add(V,I))==mul(2,add(1,I),power(add(V,1),2)))
    return rows
def newton_table(second):
    J=17 if second else 15
    data=[c(v,J) for v in range(48)]
    table=[]
    for j in range(J):
        a=[(int(v%8 in (3,5))*r[j]%2 if second else r[j]) for v,r in enumerate(data)]
        seen={}
        for n in range(48):
            if second:
                assert not a[0] or 3*n<4*(j+3)+12
            else:
                assert not a[0] or valint(factorial(n))<j+2
            for l,h in ((2*j-2,1),(2*j-3,2*(j-1))):
                for i in range(n+1):
                    e=l+i-n-1
                    if e<=0:seen[e]=(seen.get(e,0)+(-1)**n*comb(n,i)*a[0]*h)%(2 if second else 4)
            a=[(y-x)%(2 if second else 4) for x,y in zip(a,a[1:])]
        table.append({str(-i):s for i,s in seen.items() if s})
    return table
def valint(v):
    return (v&-v).bit_length()-1
def cutoff(check):
    a,b=newton_table(False),newton_table(True)
    for j in range(15):
        for v in range(1,40,2):
            # Refer back to the defining reciprocal polynomial.
            poly=c(v,17)
            check('factorial_inverse',sum(comb(v,i+1)*poly[j-i] for i in range(j+1))%4==int(j==0))
    for v in range(1,160,2):
        check('degree_two_mask',v*v*(v*v-1)//12%4==2*int(v%8 in (3,5)))
        check('even_shell_shift',v*v*(4*v*v-1)//3%4==1)
    for k in range(20):
        check('beta_one_table',sum(row.get(str(k),0) for row in a)%4==2*int(1<=k<=6))
        check('beta_two_table',sum(row.get(str(k),0) for row in b)%2==0)
    check('second_shell_table_support',[j for j,row in enumerate(b) if row]==[0,1,3,4,7,8])
    t=(1<<3)+(1<<2)
    check('Artin_Schreier_principal_part',(prod(t,t,10)^t^(1<<5)^2)==126)
    return a,b

def full_tests(check):
    # Exact Q[zeta_32] arithmetic with i=zeta_32^8
    def scalar(a):return [F(a)]+[F()]*15 if type(a)!=list else a
    def plus(*args):return [sum(v) for v in zip(*(scalar(x) for x in args))]
    def times(*args):
        out=scalar(1)
        for aa in args:
            a=scalar(aa);r=scalar(0)
            for i,c in enumerate(out):
                for j,d in enumerate(a):
                    if c and d:r[(i+j)%16]+=c*d*(-1 if i+j>=16 else 1)
            out=r
        return out
    def root32(k):
        a=scalar(0);a[k%16]=F((-1)**((k%32)//16));return a
    def pol(k):
        I=root32(8)
        return times(plus(root32(4*k),1),plus(root32(4*k),I),plus(root32(8*k),I))
    for j in range(32):
        hit=(j%8 in (4,6)) or (j%4==3)
        check('cover_puncture_polynomial',(pol(j)==scalar(0))==hit)
    for h in (1,5):
        rt=plus(root32(4*h),root32(-4*h))
        delta=times(root32(2*h),plus(1,root32(4*h)),rt,F(1,2))
        check('unit_five_square',times(pol(0),delta,delta)==pol(h))
        amp=times(delta,root32(-4*h))
        # Verify real factors and their positive signs from s=sqrt(2).
        # At 1 amplitude is (zeta^2+zeta^-2)/sqrt(2).
        # At 5 it is -(zeta^10+zeta^-10)/sqrt(2).
        check('unit_five_phase',amp==times(plus(root32(2*h),root32(-2*h)),plus(root32(4),root32(-4)),F(1 if h==1 else -1,2)))
    check('positive_half_turn_count',[j for j in range(1,5) if pol(j)==scalar(0)]==[3,4])
    # h=5 and -1 crossed laws by direct congruences on all allowed coefficients
    for r in (1,3):
        for extra in (0,2):
            diff=(13-(-5)+extra)%4
            inv1=(-r*5)%4
            inv2=(-(r+diff)*5-2*inv1)%4
            check('path_order_test',(inv2-inv1)%4==(2 if extra==2 else 0))
    # Compute both entries at P^(-k) by direct multiplication. Check
    # that five successive cover levels kill the peripheral powers.
    for n in (16,32,64,128,256):
        a,b=1,0
        for k in range(n):
            check('mask_powers',((a>>1)&1)==int(k%4 in (2,3)) and (b&1)==k%2)
            # First row times P^(-1) = [[1,1],[z,1+z]] in characteristic two.
            a,b=(a^(b<<1))&255,(a^b^(b<<1))&255
        check('peripheral_power_mod_four',all(comb(n,j)%4==0 for j in range(1,7)))
    # Test the nonconstant action on all six principal-part powers.
    for h in (5,-1):
        v=powf(3,h,16)>>1
        u0=[(powf(v,-i,16)>>i)&1 for i in range(1,7)]
        check('unit_constant',u0==([0,0,1,0,0,1] if h==5 else [1]*6))
    check('mass_degree_two',(-7*F(3,5)+1)/2==F(-8,5))
    # Direct finite products in (Z/4)[u,z]/(u^(2*N+2),z^3),
    # calculating the coefficients independently of the measure argument.
    out={}
    for N in (4,8,16,32,64):
        n=2*N+2
        def plus4(*args):return [sum(i)%4 for i in zip(*args)]
        def mul4(a,b):
            v=[0]*n
            for i,t in enumerate(a):
                if t:
                    for j,r in enumerate(b[:n-i]):v[i+j]=(v[i+j]+t*r)%4
            return v
        def scale4(a,k):return [x*k%4 for x in a]
        def inv4(a):
            v=[a[0]]+[0]*(n-1)
            assert a[0]&1
            for i in range(1,n):v[i]=-v[0]*sum(a[k]*v[i-k] for k in range(1,i+1))%4
            return v
        one=[1]+[0]*(n-1)
        M1=M2=[0]*n
        for j in range(N):
            Q=[comb(j,i)%4 for i in range(n)]
            t=plus4(Q,inv4(Q),scale4(one,-2))
            tt=mul4(t,t);t3=mul4(t,tt);t4=mul4(t,t3)
            # Psi_5(t)=25t+50t^2+35t^3+10t^4+t^5.
            den=plus4(scale4(one,25),scale4(t,50),scale4(tt,35),scale4(t3,10),t4)
            v=inv4(den)
            b=plus4(scale4(one,50),scale4(t,35),scale4(tt,10),t3)
            c=plus4(scale4(one,35),scale4(t,10),tt)
            f1=scale4(mul4(b,v),-1)
            f2=scale4(mul4(plus4(c,mul4(b,f1)),v),-1)
            M2=plus4(M2,f2,mul4(f1,M1))
            M1=plus4(M1,f1)
        def at(a,i):
            return (a[N+i]-2*a[3*N//2+i])%4
        out[str(N)]=[at(M1,0),at(M2,0),at(M1,-1)]
        if N>=16:check('direct_mod_four_winding',out[str(N)]==[1,1,2])
    return out

from math import comb,factorial
def low(v):return (v&-v).bit_length()-1
def beta(m):
 jmax=3*m+28
 cut=2*m+(4*(jmax+4))//3+4
 data=[c(v,jmax) for v in range(cut)]
 M={}
 for l in range(1+(low(m*factorial(2*m-1))+1)//2):
  n=1<<l
  masks=[(comb(n*v+m,2*m)+comb(n*v+m-1,2*m))%4 for v in range(cut)]
  for j in range(jmax):
    a=[(masks[v]*r[j])%4 for v,r in enumerate(data)]
    # T=(1+u)^(2n)-1, Y=(1+u)^n. Cumulate with Y^k.
    for k in range(cut):
        if k+1>=2*j-3 and a[0]:
            # (-1)^k T^(j-1) * (1+(Y-1))^k / (Y-1)^(k+1)
            for i in range(k+1):
                off=n*(2*j-2+i-k-1)
                if off>n:break
                base=(-1)**k*comb(k,i)*a[0]
                for e,v in [(off,1),(off-n,2*(j-1)),(off-n//2,2*(i-k-1) if n>1 else 0)]:
                    if e<=0 and v:
                        M[-e]=(M.get(-e,0)+base*v)%4
        a=[(y-x)%4 for x,y in zip(a,a[1:])]
 assert all(x%2==0 for x in M.values()),M
 normal=0
 for k,x in M.items():
    if x:normal ^= 1<<(k>>low(k) if k else 0)
 return [i for i in range(normal.bit_length()) if normal>>i&1],sorted([e for e,v in M.items() if v])

def squareclass(n,m,indices):
    # eta^n=-1, pi=eta-1
    def power(j):
        r=[0]*n;r[j%n]=(-1)**(j//n);return r
    def add(a,b,fac=1):
        return [x+fac*y for x,y in zip(a,b)]
    def rot(a,j):
        j%=2*n
        if j>=n:return [-x for x in rot(a,j-n)]
        return [-x for x in a[n-j:]]+a[:n-j]
    def mul(a,b):
        r=[0]*n
        for j,x in enumerate(a):
            if x:r=add(r,rot(b,j),x)
        return r
    def divide(a):
        assert sum(a)%2==0
        b=[0]*n;b[-1]=-sum(a)//2
        for j in reversed(range(1,n)):b[j-1]=b[j]+a[j]
        return b
    def order(a):
        for i in range(2*n+1):
            if sum(a)&1:return i
            a=divide(a)
        return 2*n+1
    pi=[power(0)]
    for j in range(2*n):pi.append(add(rot(pi[-1],1),pi[-1],-1))
    H=2*((max(indices,default=0)+1)//2)
    ratio=pi[H][:]
    for j in indices:ratio=add(ratio,pi[H-j],4)
    A,B=1,0;marked=[]
    for j in range(n):
        bit=((A if m%2==0 else B)>>(m//2))&1
        if bit:
            x=2*j+(m%2)
            assert x>=2
            marked.append(x)
            for r in (0,1):ratio=add(rot(ratio,r),rot(ratio,x),-1)
        A,B=A^(B<<1),A^B^(B<<1)
    depth=0
    while not sum(ratio)&1:
        assert any(ratio)
        ratio=divide(ratio);depth+=1
    if depth&1:return (depth,None)
    def test(a):
        root=pi[0]
        exponents=[0]
        while True:
            l=order(add(a,mul(root,root),-1))
            if l%2 or l>=2*n:break
            assert l//2>exponents[-1]
            root=add(root,pi[l//2]);exponents.append(l//2)
        return l,exponents
    out=[test(ratio),test(rot(ratio,1))]
    return (depth,out)


def verify_witness(m,indices,depth,exps,n=64):
    # Independent multiplication and reduction in Z[pi]/((1+pi)^n+1).
    # Verify the *undivided* equation; use no division by pi here.
    def reduce_pi(a):
        a=list(a)
        for j in reversed(range(n,len(a))):
            x=a[j]
            if x:
                for i in range(n):a[j-n+i]-=x*(comb(n,i)+int(i==0))
        return (a+[0]*n)[:n]
    def times(a,b):
        z=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b):z[i+j]+=x*y
        return reduce_pi(z)
    def minus(a,b):return [x-y for x,y in zip(reduce_pi(a),reduce_pi(b))]
    def order(a):
        return min([n*low(x)+i for i,x in enumerate(a) if x]+[10**6])
    def cp(j):return reduce_pi([comb(j,k) for k in range(j+1)])
    def tpow(i):return reduce_pi([0]*i+[1])
    highest=max(indices,default=0)
    L=(highest+1)//2
    value=tpow(2*L)
    for i in indices:value=minus(value,[-4*x for x in tpow(2*L-i)])
    # In P^(-j) the row entries are S_j+S_(j-1), S_j with
    # S_0=0, S_1=1, S_(j+1)=z S_j+S_(j-1).
    for j in range(1,n):
        k=m//2
        def rowbit(b):
            if b<=0 or b-1<k or (b-1-k)%2:return 0
            return comb((b-1+k)//2,k)%2
        if (rowbit(j)^(rowbit(j-1) if m%2==0 else 0)):
            mark=cp(2*j+(m%2))
            value=times(value,times(minus(cp(0),mark),minus(cp(1),mark)))
    assert order(value)==depth and depth%2==0 and 2*L<n
    r=reduce_pi([int(k in exps) for k in range(n)])
    diff=minus(value,times(tpow(depth),times(r,r)))
    assert order(diff)>depth+2*n
    return min(order(diff)-depth,2*n+1)

def level128(check):
    data=[]
    for m in range(1,16):
        I,nonpos=beta(m)
        depth,tests=squareclass(64,m,I)
        val0,s=tests[0]
        check('cyclotomic_square_search',val0==129 and tests[1][0]==1 and depth%2==0)
        check('cyclotomic_square_replay',verify_witness(m,I,depth,s)==129)
        data.append(dict(m=m,word_length=2*m+1,AS=I,nonpositive=nonpos,valuation=depth,root=s))
    return data


def odd_controls(check):
    # The even-index recurrence on H and the support for the unit at five.
    for m in (2,4,8,16,32,64):
        A,B=1,0
        J=set(range(m//2+1,3*m//2+1))
        S=set()
        for j in range(2*m):
            bit=(A^prod(4*inv(7,m+1),B,m+1))>>(m//2)&1
            if bit:S.add(j)
            A,B=A^(B<<1),A^B^(B<<1)
        check('unit_support',S=={5*j%(2*m) for j in J})
        check('arc_sign',len(S&{1,2})==1)
        neg=sum(5*r<8*m for r in range(m+1,2*m))
        check('sine_parity',neg==3*m//5 and ((6*m//5-neg)%2==int((2*m+1)%3!=0)))
    for m in range(1,25):
        n=128
        def selected(idx,size):
            A,B=1,0
            ans=set()
            for i in range(size):
                if ((B if idx%2 else A)>>(idx//2))&1:ans.add(i)
                A,B=A^(B<<1),A^B^(B<<1)
            return ans
        a=selected(m,n)
        b=selected(2*m,2*n)
        req={2*i for i in a}|{((2*i if m%2 else -2*i)+1)%(2*n) for i in a}
        check('doubled_support',b==req)
        counts=set()
        for i in a:
            r=4*i+(2 if m%2 else 0)
            for k in (r-2,r):
                assert k%(4*n)
                counts^={min(k,4*n-k)}
        for i in b:
            for k in (2*i-1,2*i):
                assert k%(4*n)
                counts^={min(k,4*n-k)}
        check('paired_factors',not counts)
    # Check the leading order and the forbidden coordinates independently.
    N=513
    for j in range(1,172):
        diff=powf(0b101010,j,N)^(1<<j)
        check('substitution_order',low(diff)==j+2*(j&-j))
        check('fixed_coordinates',not any((diff>>k)&1 for k in (1,2,4,8,16,32,64,128,256,512)))

def level256(check):
    rows=[]
    for m in range(16,25):
        I,N=beta(m)
        d,tests=squareclass(128,m,I)
        value,s=tests[0]
        check('extended_square_search',value==257 and d%2==0 and tests[1][0]==1)
        check('extended_square_replay',verify_witness(m,I,d,s,128)==257)
        rows.append(dict(m=m,word_length=2*m+1,AS=I,nonpositive=N,valuation=d,root=s))
    return rows

def main():
    if not __debug__:raise RuntimeError('Run with assertions enabled')
    n=Counter()
    def check(group,ok):
        assert ok,(group,n[group])
        n[group]+=1
    complex_controls(check)
    word_controls(check)
    proof=bin_products(check)
    table1,table2=cutoff(check)
    cy=sixteen(check);w5=full_tests(check);high=level128(check)
    odd_controls(check)
    extra=level256(check)
    combined=high+extra
    for row in combined[1::2]:
        check('doubled_principal',row['nonpositive']==[2*x for x in combined[row['m']//2-1]['nonpositive']])
    return dict(level256=extra,total=sum(n.values()),groups=dict(sorted(n.items())),winding_h3=proof,winding_h5=w5,level128=high,
        first_shell=table1,second_shell=table2,cyclotomic=cy,run_status='completed')
if __name__=='__main__':print(json.dumps(main(),sort_keys=True,indent=2))
