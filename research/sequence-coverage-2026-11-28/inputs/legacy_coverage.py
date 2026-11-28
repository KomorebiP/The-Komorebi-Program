#!/usr/bin/env python3
# Author: Komorebi P.
"""Typed family rules; source admission is conditional on the exact archived declaration.
No fitted prefixes are used as proofs. All arithmetic is exact.
"""
import ast, re, math, itertools, functools, json, hashlib, collections
from fractions import Fraction as F
from math import comb, factorial, gcd, isqrt
from sympy import kronecker_symbol

class Reject(Exception): pass

def require(x,msg):
    if not x: raise Reject(msg)
def canon(x):return json.dumps(x,sort_keys=True,separators=(',',':'),ensure_ascii=False)
def stable(prefix,x):return prefix+'-'+hashlib.sha256(canon(x).encode()).hexdigest()[:32]
def c(n,k): return comb(n,k) if 0<=k<=n else 0

def divisors(n):
    a=[]; b=[]
    for d in range(1,isqrt(n)+1):
        if n%d==0:
            a.append(d)
            if d*d!=n:b.append(n//d)
    return a+b[::-1]
@functools.lru_cache(None)
def mu(n):
    k=0;d=2
    while d*d<=n:
        if n%d==0:
            n//=d;k+=1
            if n%d==0:return 0
        d+=1
    return (-1)**(k+(n>1))
@functools.lru_cache(None)
def phi(n):
    x=n;d=2
    while d*d<=n:
        if n%d==0:
            x-=x//d
            while n%d==0:n//=d
        d+=1
    if n>1:x-=x//n
    return x

def trim(a):
    a=list(a)
    while len(a)>1 and not a[-1]:a.pop()
    return a or [0]
def padd(a,b):return trim([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))])
def pmul(a,b):
    require(len(a)+len(b)<=520,'polynomial degree cap')
    z=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y:z[i+j]+=x*y
    require(max(abs(x).bit_length() if isinstance(x,int) else max(x.numerator.bit_length(),x.denominator.bit_length()) for x in z)<=50000,'coefficient bit cap')
    return trim(z)
def ppow(a,k):
    require(0<=k<=256,'polynomial power cap');r=[1]
    while k:
        if k&1:r=pmul(r,a)
        k//=2
        if k:a=pmul(a,a)
    return r

def series(p,q,N):
    require(q[0]==1,'normalization');a=[];nz=[(i,t) for i,t in enumerate(q) if i and t]
    for k in range(N):
        t=(p[k] if k<len(p) else 0)-sum(t*a[k-i] for i,t in nz if i<=k)
        require(abs(t).bit_length()<=200000 if isinstance(t,int) else True,'coefficient bit cap');a.append(t)
    return a

def rational_ast(node):
    if isinstance(node,ast.Constant) and type(node.value) is int:
        require(abs(node.value).bit_length()<4096,'integer cap');return [node.value],[1]
    if isinstance(node,ast.Name) and node.id=='x':return [0,1],[1]
    if isinstance(node,ast.UnaryOp) and isinstance(node.op,(ast.UAdd,ast.USub)):
        p,q=rational_ast(node.operand);return ([-v for v in p] if isinstance(node.op,ast.USub) else p),q
    require(isinstance(node,ast.BinOp),'rational AST')
    p,q=rational_ast(node.left)
    if isinstance(node.op,ast.Pow):
        k=literal_int(node.right);require(abs(k)<=256,'power cap')
        if k<0:p,q=q,p;k=-k
        return ppow(p,k),ppow(q,k)
    r,s=rational_ast(node.right)
    if isinstance(node.op,ast.Add):return padd(pmul(p,s),pmul(r,q)),pmul(q,s)
    if isinstance(node.op,ast.Sub):return padd(pmul(p,s),[-v for v in pmul(r,q)]),pmul(q,s)
    if isinstance(node.op,ast.Mult):return pmul(p,r),pmul(q,s)
    if isinstance(node.op,ast.Div):return pmul(p,s),pmul(q,r)
    raise Reject('rational operator')

def literal_int(node):
    if isinstance(node,ast.Constant) and type(node.value) is int:return node.value
    if isinstance(node,ast.UnaryOp) and isinstance(node.op,(ast.UAdd,ast.USub)):return literal_int(node.operand)*(1 if isinstance(node.op,ast.UAdd) else -1)
    raise Reject('nonconstant integer')

def rational_model(expr,offset,terms):
    require(len(expr)<650 and re.fullmatch(r'[0-9x+*/^()\- \t]+',expr,re.I),'rational lexical grammar')
    expr=expr.lower();node=ast.parse(expr.replace('^','**'),mode='eval').body;p,q=rational_ast(node)
    require(q!=[0],'zero denominator')
    # Cancel common monomial at zero, not arbitrary cancellation. The census later reduces P/Q.
    while q[0]==0 and p[0]==0 and len(p)>1 and len(q)>1:p=p[1:];q=q[1:]
    require(q[0]!=0,'pole at zero');v=q[0];p=[F(z,v) for z in p];q=[F(z,v) for z in q]
    require(all(z.denominator==1 for z in p+q),'nonintegral normalized P/Q; defer')
    p=list(map(int,p));q=list(map(int,q));require(offset>=0 and offset<=512,'offset cap')
    # Coefficient convention: test mathematical-index and local-index separately.
    candidates=[]
    if offset and all(t==0 for t in p[:offset]):candidates.append((trim(p[offset:]),'mathematical'))
    candidates.append((p,'local' if offset else 'mathematical_and_local'))
    # Do not fit parameters: the source rational expression fixes each candidate.
    for pp,convention in candidates:
        if series(pp,q,len(terms))==terms:return {'family':'rational_ogf','params':{'p':pp,'q':q,'coefficient_convention':convention},'offset':offset,'domain':'Z','source_expression':expr}
    raise Reject('rational source window mismatch')

def gaussian(n,k,q):
    if k<0 or k>n:return 0
    if q==1:return comb(n,k)
    if q==-1:return 0 if n%2==0 and k%2==1 else c(n//2,k//2)
    # Product has nonzero denominator. Integrality follows from q-Pascal.
    num=den=1
    k=min(k,n-k)
    for j in range(1,k+1):num*=q**(n-j+1)-1;den*=q**j-1
    require(num%den==0,'Gaussian division');return num//den

def q_pascal(n,k,q):
    a=[1]
    for i in range(1,n+1):a=[1]+[(a[j] if j<len(a) else 0)+q**(i-j)*a[j-1] for j in range(1,i+1)]
    return a[k] if 0<=k<=n else 0

def iroot(a,k):
    require(a>=0 and k>0,'root domain')
    if a<2:return a
    lo=0;hi=1<<((a.bit_length()+k-1)//k)
    while hi-lo>1:
        m=(lo+hi)//2
        if m**k<=a:lo=m
        else:hi=m
    return hi if hi**k<=a else lo

def rounded_power(n,b,k,mode):
    a=b**n;r=iroot(a,k)
    if mode=='down':return r
    if mode=='up':return r+(r**k<a)
    return r+((2*r+1)**k<=2**k*a)

def exp_floor_factorial(n,a,b):
    x=F(a,b);require(x>=0 and x<=50,'exp argument cap')
    f=factorial(n);term=F(1);s=term
    if not x:return f
    # positive Taylor and geometric remainder: next ratio <= x/(j+2).
    for j in range(1,20000):
        term*=x/j;s+=term
        r=x/(j+2)
        if r<1:
            err=term*x/(j+1)/(1-r);l=s*f;u=(s+err)*f
            if l.numerator//l.denominator==u.numerator//u.denominator:return l.numerator//l.denominator
    raise Reject('exp interval budget')

def word_packets(b,N):
    w=[[0]*(b*b) for _ in range(N+1)];w[0][0]=1
    for n in range(N):
        for t in range(b):
            for s in range(b):
                v=w[n][t*b+s]
                if v:
                    for x in range(b):w[n+1][((t+x)%b)*b+(s+t*x)%b]+=v
    return w
@functools.lru_cache(maxsize=128)
def packets(b,N):return word_packets(b,N)

def lyndon(n,b,t,s,W):
    if n==0:return 0
    total=0
    for r in divisors(n):
        m=mu(r)
        if m:
            for u in range(b):
                if r*u%b!=t:continue
                for v in range(b):
                    if (r*v+comb(r,2)*u*u)%b==s:total+=m*W[n//r][u*b+v]
    require(total%n==0 and total>=0,'Lyndon orbit division');return total//n

def necklaces(n,b,bracelet=False,primitive=False):
    if n==0:return 1 if not primitive else 0
    if primitive:return sum(mu(d)*necklaces(n//d,b,bracelet,False) for d in divisors(n))
    r=sum(phi(d)*b**(n//d) for d in divisors(n));require(r%n==0,'rotation division')
    if not bracelet:return r//n
    ref=n*b**((n+1)//2) if n%2 else n//2*(b**(n//2)+b**(n//2+1))
    require((r+ref)%(2*n)==0,'dihedral division');return (r+ref)//(2*n)

def rooted_trees(N):
    a=[0]*(N+1)
    if N:a[1]=1
    b=[0]*(N+1)
    for n in range(1,N):
        for j in range(n,N+1,n):b[j]+=n*a[n]
        # coefficient of x^(n+1) in x exp(sum T(x^k)/k)
        z=sum(b[j]*a[n+1-j] for j in range(1,n+1));require(z%n==0,'rooted tree integrality');a[n+1]=z//n
    return a

def digit_set_values(b,D,N,exact=True):
    # BFS over legal words in length/lexicographic order; exact-set filtering.
    out=[];L=1;D=sorted(D);required=set(D)
    while len(out)<N:
        require(L<=1000,'digit length cap')
        for lead in D:
            if lead==0:continue
            for suf in itertools.product(D,repeat=L-1):
                if exact and set((lead,)+suf)!=required:continue
                x=lead
                for d in suf:x=x*b+d
                out.append(x)
                if len(out)==N:return out
        L+=1
    return out

def power_sum_values(b,k,N):
    # increasing order by highest exponent, then increasing lower-position mask.
    out=[];h=k-1
    while len(out)<N:
        require(h<=1000,'exponent cap')
        # recursion via combinadic colex unranking; numeric order equals colex.
        for r in range(min(comb(h,k-1),N-len(out))):
            rr=r;upper=h;v=b**h
            for j in range(k-1,0,-1):
                i=upper-1
                while comb(i,j)>rr:i-=1
                rr-=comb(i,j);v+=b**i;upper=i
            out.append(v)
        h+=1
    return out

def palindrome_values(b,d,N):
    out=[];L=1
    while len(out)<N:
        H=(L+1)//2
        for tail in itertools.product(range(b),repeat=H-1):
            digits=(d,)+tail;all_digits=digits+digits[:L//2][::-1]
            x=0
            for v in all_digits:x=x*b+v
            out.append(x)
            if len(out)==N:return out
        L+=1
    return out

def model(family,offset,**params):return {'family':family,'params':params,'offset':offset,'domain':'Z'}

def match_name(name,o):
    s=name.strip().rstrip('.').lower(); m=None
    if m:=re.fullmatch(r'gaussian binomial coefficients?\s*\[\s*(n|2n)\s*,\s*(\d+|n|n/2)\s*\]\s*for q\s*=\s*(-?\d+)',s):
        u,v,q=m.groups();q=int(q);require(o>=0 and abs(q)<=1000,'Gaussian domain')
        if u=='n' and v.isdigit():return model('gaussian_fixed',o,q=q,k=int(v))
        if u=='2n' and v=='n':return model('gaussian_central',o,q=q)
        if u=='n' and v=='n/2':return model('gaussian_middle',o,q=q)
    if m:=re.fullmatch(r'sum of (?:\(gaussian\) q-binomial coefficients|gaussian binomial coefficients \[n,k\]) for q\s*=\s*(-?\d+)(?: and k=0\.\.n)?',s):
        require(o>=0,'Gaussian sum domain');return model('gaussian_sum',o,q=int(m[1]))
    if m:=re.fullmatch(r'binomial coefficients? c\(n,\s*(\d+)\)',s):
        require(o>=0 and int(m[1])<=1000,'binomial domain');return model('binomial_fixed',o,k=int(m[1]))
    if m:=re.fullmatch(r'legendre symbol \(n,\s*(\d+)\)',s):
        p=int(m[1]);require(p>2 and p<=100000 and all(p%d for d in range(2,isqrt(p)+1)),'odd prime modulus');return model('legendre_periodic',o,p=p)
    if m:=re.fullmatch(r'number of nonempty subsets of \{1,\s*2,\s*\.\.\.,\s*n\} in which exactly (\d+)/(\d+) of the elements are <= (?:\(n\s*([+-])\s*(\d+)\)|n)/(\d+)',s):
        a,b,sg,z,d=m.groups();a,b,d=int(a),int(b),int(d);shift=(int(z)*(1 if sg=='+' else -1)) if z else 0;g=gcd(a,b);a//=g;b//=g;require(o>=0 and 0<a<b and d>0,'subset domain');return model('subset_fraction',o,a=a,b=b,shift=shift,d=d)
    if m:=re.fullmatch(r'powers of (square|cube|fourth|fifth|sixth|seventh|eighth|ninth|tenth) root of (\d+) rounded (down|up|to nearest integer)',s):
        k={'square':2,'cube':3,'fourth':4,'fifth':5,'sixth':6,'seventh':7,'eighth':8,'ninth':9,'tenth':10}[m[1]];b=int(m[2]);require(o>=0 and b>=1,'root power domain');return model('rounded_root_power',o,b=b,k=k,mode=m[3])
    if m:=re.fullmatch(r'\[\s*exp\((\d+)\s*/\s*(\d+)\)\s*\*\s*n!\s*\]',s):
        a,b=map(int,m.groups());require(o>=0 and b>0 and a<=50*b,'exp floor domain');return model('exp_factorial_floor',o,a=a,b=b,brackets='floor interpretation')
    if m:=re.fullmatch(r'sums of (\d+|two|three|four) distinct powers of (\d+)',s):
        k=int(m[1]) if m[1].isdigit() else {'two':2,'three':3,'four':4}[m[1]];b=int(m[2]);require(o in (0,1) and b>=2 and 1<=k<=100,'power sum domain');return model('power_sum_enum',o,b=b,k=k)
    if m:=re.fullmatch(r'numbers whose set of base-(\d+) digits is (a subset of )?\{([\d, ]+)\}',s):
        b=int(m[1]);D=sorted(set(map(int,m[3].split(','))));require(o in (0,1) and 2<=b<=100 and len(D)>=2 and 0<max(D)<b and min(D)>=0,'digit language domain');require(0 not in D or not m[2],'zero membership ambiguity');return model('digit_set_enum',o,b=b,D=D,exact=not bool(m[2]))
    if m:=re.fullmatch(r'base-(\d+) palindromes that start with (\d+)',s):
        b,d=map(int,m.groups());require(o in (0,1) and 0<d<b<=100,'palindrome domain');return model('palindrome_enum',o,b=b,d=d)
    if m:=re.fullmatch(r'coefficients in expansion of dirichlet series product_p \(1-\s*\(kronecker\(m,\s*p\)\+1\)\s*\*p\^\(-s\)\s*\+\s*kronecker\(m,\s*p\)\s*\*p\^\(-2s\)\)\^\(-1\) for m = (-?\d+)',s):
        require(o>=1,'Dirichlet domain');return model('kronecker_divisor_sum',o,m=int(m[1]))
    if m:=re.fullmatch(r'number of strings of length n over z_(\d+) with trace (\d+) and subtrace (\d+)',s):
        b,t,u=map(int,m.groups());require(o>=0 and 2<=b<=30 and 0<=t<b and 0<=u<b,'ring state domain');return model('trace_subtrace_words',o,b=b,t=t,s=u)
    if m:=re.fullmatch(r'number of (\d+)-ary lyndon words of length n (?:over z_\1 )?with trace (\d+) and subtrace (\d+)(?: over z_\1)?',s):
        b,t,u=map(int,m.groups());require(o>=1 and 2<=b<=30 and 0<=t<b and 0<=u<b and ('z_' in s or all(b%d for d in range(2,isqrt(b)+1))),'Lyndon ring domain');return model('trace_subtrace_lyndon',o,b=b,t=t,s=u)
    if m:=re.fullmatch(r'number of n-bead necklaces with (\d+) colors(?: when turning over is not allowed; also .*|)',s):
        require(o>=0 and 2<=int(m[1])<=10000,'necklace domain');return model('necklaces',o,b=int(m[1]),bracelet=False,primitive=False)
    if m:=re.fullmatch(r'number of necklaces with n beads of (\d+) colors, allowing turning over(?: \(these are also called bracelets\))?',s):
        require(o>=0,'necklace domain');return model('necklaces',o,b=int(m[1]),bracelet=True,primitive=False)
    if m:=re.fullmatch(r'number of (aperiodic )?bracelets \(turn(?:\s*over) necklaces\) (?:with|of) n beads of (\d+) colors',s):
        require(o>=0,'bracelet domain');return model('necklaces',o,b=int(m[2]),bracelet=True,primitive=bool(m[1]))
    if m:=re.fullmatch(r'number of aperiodic necklaces of n beads of (\d+) colors(?:; dimensions of free lie algebras)?',s):
        require(o>=1,'primitive necklace domain');return model('necklaces',o,b=int(m[1]),bracelet=False,primitive=True)
    if m:=re.fullmatch(r'(nearest integer to|ceiling of|floor of) gamma\(n\s*\+\s*(\d+)/(\d+)\)\s*/\s*gamma\((\d+)/(\d+)\)',s):
        mode,a,b,c0,d=m.groups();a,b,c0,d=map(int,(a,b,c0,d));require(o>=0 and a>0 and b>0 and d>0 and a*d==b*c0,'rising factorial ratio');return model('rounded_rising_factorial',o,a=a,b=b,mode=mode)
    if m:=re.fullmatch(r'(?:number of|half the number of) length n integer sequences with sum zero and sum of squares (\d+)',s):
        E=int(m[1]);half=s.startswith('half');require(o>=0 and E>0,'positive energy');return model('integer_energy_packet',o,E=E,half=half)
    if m:=re.fullmatch(r'number of (n|\d+\*?n|\d+)\s*x\s*(n|\d+\*?n|\d+)\s+(?:0\.\.(\d+) arrays|binary arrays|\(0,1\)-matrices) with row sums (n|\d+\*?n|\d+) and column sums (n|\d+\*?n|\d+)',s):
        h,w,B,r,c0=m.groups();B=int(B or 1);require(o>=0 and 0<=B<=10,'bounded matrix domain')
        def lin(t):
            if t=='n':return [1,0]
            if t.endswith('n'):return [int(t[:-1].rstrip('*')),0]
            return [0,int(t)]
        return model('bounded_matrix_margins',o,h=lin(h),w=lin(w),B=B,r=lin(r),c=lin(c0))
    if s=='number of unlabeled rooted trees with n nodes (or connected functions with a fixed point)' and o==0:return model('rooted_trees',o)
    return None

def energy_values(E,half,o,N):
    # Coefficient of y^E z^0 in (sum_{|j|<=sqrt(E)} z^j y^{j^2})^n.
    require(E<=200,'energy DP resource cap');D={(0,0):1};out=[];J=range(-isqrt(E),isqrt(E)+1)
    for n in range(o+N):
        if n>=o:
            z=D.get((E,0),0);require(not half or z%2==0,'energy sign involution');out.append(z//2 if half else z)
        if n==o+N-1:break
        A=collections.defaultdict(int)
        for (e,t),v in D.items():
            for j in J:
                if e+j*j<=E:A[e+j*j,t+j]+=v
        D=A
    return out

@functools.lru_cache(maxsize=1024)
def matrix_margins(h,w,r,c0,B):
    # Transpose and complement preserve counts. Histograms quotient column permutations.
    require(min(h,w,r,c0,B)>=0,'matrix nonnegative parameters')
    if h==0 or w==0:return int((h==0 or r==0) and (w==0 or c0==0))
    if h*r!=w*c0 or r>w*B or c0>h*B:return 0
    if w*B-r<r:r,c0=w*B-r,h*B-c0
    if c0>r:h,w,r,c0=w,h,c0,r
    if r==0:return 1
    require(h<=80 and w<=80 and c0<=24 and r<=36,'matrix resource cap')
    budget=[0]
    @functools.lru_cache(None)
    def rec(hist):
        budget[0]+=1;require(budget[0]<=120000,'matrix state budget')
        left=sum(j*v for j,v in enumerate(hist))
        if left==0:return 1
        if left%r:return 0
        remaining=left//r
        if any(v and j>remaining*B for j,v in enumerate(hist)):return 0
        total=0
        H=list(hist)
        # Distribute x=0..min(B,j) among columns with residual capacity j.
        def groups(j,need,mult):
            nonlocal total
            if j==0:
                if need==0:
                    budget[0]+=1;require(budget[0]<=120000,'matrix transition budget');total+=mult*rec(tuple(H))
                return
            count=hist[j];cap=min(B,j)
            def distribute(x,rem,k,mul):
                if x==0:
                    groups(j-1,k,mul);return
                for z in range(min(rem,k//x)+1):
                    H[j]-=z;H[j-x]+=z
                    distribute(x-1,rem-z,k-x*z,mul*comb(rem,z))
                    H[j]+=z;H[j-x]-=z
            distribute(cap,count,need,mult)
        groups(len(hist)-1,r,1)
        return total
    return rec(tuple([0]*c0+[w]))

def value_list(m,N):
    f=m['family'];p=m['params'];o=m['offset'];ns=range(o,o+N)
    require(0<=o+N<=5000 or f in ('legendre_periodic',),'index cap')
    if f=='rational_ogf':return series(p['p'],p['q'],N)
    if f=='algebraic_half_power':
        h=p['h'];sg=p['sign'];z=[1]
        for n in range(1,o+N):
            v=sum((2*sg*j-4*(n-j))*h[j]*z[n-j] for j in range(1,min(n,len(h)-1)+1))
            require(v%n==0,'half-power integral coefficient');z.append(v//n)
        return z[o:]
    if f=='egf_log_polynomial':
        c0=p['c'];z=[1]
        for n in range(1,o+N):z.append(sum(comb(n-1,j-1)*c0[j-1]*z[n-j] for j in range(1,min(n,len(c0))+1)))
        return z[o:]
    if f=='egf_colored_partitions':
        a,b=p['a'],p['b'];z=[1]
        for n in range(1,o+N):z.append(sum(comb(n-1,j-1)*(a**j//b)*z[n-j] for j in range(1,n+1)))
        return z[o:]
    if f=='gaussian_fixed':return [gaussian(n,p['k'],p['q']) for n in ns]
    if f=='gaussian_central':return [gaussian(2*n,n,p['q']) for n in ns]
    if f=='gaussian_middle':return [gaussian(n,n//2,p['q']) for n in ns]
    if f=='gaussian_sum':return [sum(gaussian(n,k,p['q']) for k in range(n+1)) for n in ns]
    if f=='binomial_fixed':return [c(n,p['k']) for n in ns]
    if f=='legendre_periodic':return [0 if n%p['p']==0 else (1 if pow(n,(p['p']-1)//2,p['p'])==1 else -1) for n in ns]
    if f=='subset_fraction':
        a,b,shift,d=(p[k] for k in ('a','b','shift','d'));z=[]
        for n in ns:
            l=max(0,min(n,(n+shift)//d));r=n-l;z.append(sum(c(l,a*j)*c(r,(b-a)*j) for j in range(1,min(l//a,r//(b-a))+1)))
        return z
    if f=='rounded_root_power':return [rounded_power(n,p['b'],p['k'],p['mode']) for n in ns]
    if f=='exp_factorial_floor':return [exp_floor_factorial(n,p['a'],p['b']) for n in ns]
    if f=='power_sum_enum':return power_sum_values(p['b'],p['k'],N)
    if f=='digit_set_enum':return digit_set_values(p['b'],p['D'],N,p['exact'])
    if f=='palindrome_enum':return palindrome_values(p['b'],p['d'],N)
    if f=='kronecker_divisor_sum':return [sum(int(kronecker_symbol(p['m'],d)) for d in divisors(n)) for n in ns]
    if f in ('trace_subtrace_words','trace_subtrace_lyndon'):
        b,t,s=p['b'],p['t'],p['s'];W=packets(b,o+N-1)
        return [W[n][t*b+s] if f.endswith('words') else lyndon(n,b,t,s,W) for n in ns]
    if f=='rounded_rising_factorial':
        v=F(1);z=[];mode=p['mode'];a,b=p['a'],p['b']
        for n in range(o+N):
            if n>=o:
                w=v if mode!='nearest integer to' else v+F(1,2)
                z.append(-((-v.numerator)//v.denominator) if mode=='ceiling of' else w.numerator//w.denominator)
            v*=F(a+b*n,b)
        return z
    if f=='integer_energy_packet':return energy_values(p['E'],p['half'],o,N)
    if f=='bounded_matrix_margins':
        return [matrix_margins(*(p[k][0]*n+p[k][1] for k in ('h','w','r','c')),p['B']) for n in ns]
    if f=='necklaces':return [necklaces(n,p['b'],p['bracelet'],p['primitive']) for n in ns]
    if f=='rooted_trees':return rooted_trees(o+N-1)[o:]
    if f=='formula_integer':
        node=ast.parse(p['expr'],mode='eval').body
        return [int_expr(node,n,o) for n in ns]
    raise Reject('unsupported family')

# Exact integer formula language, with affine nonnegative-argument proof.
def affine(node):
    if isinstance(node,ast.Name) and node.id=='n':return 1,0
    if isinstance(node,ast.Constant) and type(node.value) is int:return 0,node.value
    if isinstance(node,ast.UnaryOp) and isinstance(node.op,(ast.UAdd,ast.USub)):
        a,b=affine(node.operand);return (a,b) if isinstance(node.op,ast.UAdd) else (-a,-b)
    if isinstance(node,ast.BinOp):
        a,b=affine(node.left);c,d=affine(node.right)
        if isinstance(node.op,ast.Add):return a+c,b+d
        if isinstance(node.op,ast.Sub):return a-c,b-d
        if isinstance(node.op,ast.Mult) and (a==0 or c==0):return a*d+b*c,b*d
    raise Reject('nonaffine guard')
def guard(node,o):
    a,b=affine(node);require(a>=0 and a*o+b>=0,'nonnegative affine guard')
def validate_int(node,o):
    if isinstance(node,ast.Constant) and type(node.value) is int:require(abs(node.value).bit_length()<=4096,'literal cap');return
    if isinstance(node,ast.Name) and node.id=='n':return
    if isinstance(node,ast.UnaryOp) and isinstance(node.op,(ast.UAdd,ast.USub)):validate_int(node.operand,o);return
    if isinstance(node,ast.BinOp):
        require(isinstance(node.op,(ast.Add,ast.Sub,ast.Mult,ast.Pow,ast.Mod,ast.FloorDiv)),'integer operation')
        validate_int(node.left,o);validate_int(node.right,o)
        if isinstance(node.op,ast.Pow):guard(node.right,o)
        if isinstance(node.op,(ast.Mod,ast.FloorDiv)):require(literal_int(node.right)>0,'positive constant denominator')
        return
    if isinstance(node,ast.Call) and isinstance(node.func,ast.Name) and not node.keywords:
        name=node.func.id;ar={'binomial':2,'binom':2,'c':2,'factorial':1,'abs':1,'gcd':2,'min':2,'max':2,'isqrt':1}
        require(name in ar and len(node.args)==ar[name],'function arity')
        for a in node.args:validate_int(a,o)
        if name in ('binomial','binom','c','factorial','isqrt'):
            for a in node.args:guard(a,o)
        return
    raise Reject('integer grammar')
def int_expr(node,n,o):
    if isinstance(node,ast.Constant):return node.value
    if isinstance(node,ast.Name):return n
    if isinstance(node,ast.UnaryOp):return int_expr(node.operand,n,o)*(1 if isinstance(node.op,ast.UAdd) else -1)
    if isinstance(node,ast.BinOp):
        a,b=int_expr(node.left,n,o),int_expr(node.right,n,o)
        if isinstance(node.op,ast.Add):z=a+b
        elif isinstance(node.op,ast.Sub):z=a-b
        elif isinstance(node.op,ast.Mult):z=a*b
        elif isinstance(node.op,ast.Mod):z=a%b
        elif isinstance(node.op,ast.FloorDiv):z=a//b
        else:
            require(0<=b<=20000 and (max(1,abs(a).bit_length())*b)<=200000,'exponent budget');z=a**b
    else:
        f=node.func.id;args=[int_expr(a,n,o) for a in node.args]
        if f in ('binomial','binom','c','factorial'):require(max(args)<=20000,'argument cap')
        z={'binomial':c,'binom':c,'c':c,'factorial':factorial,'abs':abs,'gcd':gcd,'min':min,'max':max,'isqrt':isqrt}[f](*args)
    require(abs(z).bit_length()<=200000,'integer budget');return z

def match_formula(body,o,terms):
    # Strip an attribution, not mathematical content. Exact full clause otherwise.
    if re.search(r'\b(conjectur\w*|empirical|guess\w*|apparently|seems|assuming)\b',body,re.I):return None
    s=re.split(r'\s+-\s+_[^_]+_',body,maxsplit=1)[0].strip().rstrip('.')
    if m:=re.fullmatch(r'(?:g\.\s*f\.|ogf|o\.g\.f\.|generating function)\s*[:=]\s*(.+)',s,re.I):
        expr=m[1].strip().rstrip('.')
        if re.fullmatch(r'[0-9x+*/^()\- \t]+',expr,re.I):return rational_model(expr,o,terms)
    if m:=re.fullmatch(r'a\(n\)\s*=\s*sum_\{d\|n\}\s*kronecker\((-?\d+),\s*d\)',s,re.I):
        require(o>=1,'Dirichlet domain');return model('kronecker_divisor_sum',o,m=int(m[1]))
    if m:=re.fullmatch(r'a\(n\)\s*=\s*(.+)',s,re.I):
        expr=m[1].strip().lower().replace('^','**');require(len(expr)<450,'formula length cap')
        expr=re.sub(r'\b(n|\d+|\([^()]+\))!',r'factorial(\1)',expr)
        if not re.fullmatch(r'[0-9a-z_+*/%(),\- \t]+',expr) or re.search(r'\ba\s*\(|a\d{6}|\bmod\b',expr):return None
        node=ast.parse(expr,mode='eval').body;validate_int(node,o)
        return model('formula_integer',o,expr=ast.unparse(node))
    return None

def scalar_view(m):
    """Return a certified local P/Q when available; q=1 constant specializations covered."""
    f=m['family'];p=m['params'];o=m['offset']
    if f=='rational_ogf':return p['p'],p['q']
    if f=='legendre_periodic':
        k=p['p'];require(k<=512,'period cap');return trim(value_list(m,k)),[1]+[0]*(k-1)+[-1]
    if f=='binomial_fixed':
        k=p['k'];require(k<=256,'binomial order cap');Q=ppow([1,-1],k+1) if k<256 else [(-1)**j*comb(k+1,j) for j in range(k+2)]
    elif f=='gaussian_fixed':
        k,q=p['k'],p['q'];require(k<=128 and abs(q)>=2,'Gaussian scalar cap');Q=[1]
        for j in range(k+1):Q=pmul(Q,[1,-q**j])
    else:return None
    a=value_list(m,len(Q));P=trim(pmul(a,Q)[:len(Q)-1]);return P,Q


def match_extended(body,o):
    # Strict source declarations; no coefficient fitting. Offset zero only to avoid implicit shifts.
    if o!=0 or re.search(r'\b(conjectur\w*|empirical|guess\w*|apparently|seems|assuming)\b',body,re.I):return None
    s=re.split(r'\s+-\s+_[^_]+_',body,maxsplit=1)[0].strip().rstrip('.')
    if m:=re.fullmatch(r'(?:e\.\s*g\.\s*f\.|egf|exponential generating function)\s*[:=]\s*exp\((.+)\)',s,re.I):
        e=m[1].lower().replace(' ','')
        if k:=re.fullmatch(r'\(exp\((\d+)\*x\)-1\)/(\d+)',e):
            a,b=map(int,k.groups());require(0<a<=1000 and 0<b and a%b==0,'colored partition weight domain')
            return model('egf_colored_partitions',o,a=a,b=b)
        if re.fullmatch(r'[0-9x+*/^()\-]+',e) and len(e)<450:
            p,q=rational_ast(ast.parse(e.replace('^','**'),mode='eval').body);require(len(q)==1 and q[0] and p[0]==0 and len(p)<=65,'polynomial log EGF domain')
            c0=[F(p[j]*factorial(j),q[0]) for j in range(1,len(p))];require(all(c.denominator==1 for c in c0),'integer exponential log coefficients')
            return model('egf_log_polynomial',o,c=list(map(int,c0)))
    if m:=re.fullmatch(r'(?:g\.\s*f\.|ogf|o\.g\.f\.|generating function)\s*[:=]\s*(1\s*/\s*)?sqrt\((.+)\)',s,re.I):
        e=m[2].lower().replace(' ','');require(len(e)<450 and re.fullmatch(r'[0-9x+*/^()\-]+',e),'algebraic grammar')
        p,q=rational_ast(ast.parse(e.replace('^','**'),mode='eval').body);require(len(q)==1 and q[0] and p[0]==q[0] and len(p)<=65,'half power polynomial domain')
        h=[0]+[F(t,4*q[0]) for t in p[1:]];require(all(F(t).denominator==1 for t in h),'4-divisible algebraic perturbation')
        return model('algebraic_half_power',o,h=list(map(int,h)),sign=-1 if m[1] else 1)
    return None


def energy_support_coefficients(E,half=False):
    # Choose nonzero support locations; the ordered nonzero tuple count is independent of n.
    require(0<E<=200,'energy support resource cap')
    J=[j for j in range(-isqrt(E),isqrt(E)+1) if j];D={(0,0):1};C=[0]
    for k in range(1,E+1):
        A=collections.defaultdict(int)
        for (e,t),v in D.items():
            for j in J:
                if e+j*j<=E:A[e+j*j,t+j]+=v
        D=A;z=D.get((E,0),0);require(not half or z%2==0,'sign involution');C.append(z//2 if half else z)
        if not D:break
    return C
