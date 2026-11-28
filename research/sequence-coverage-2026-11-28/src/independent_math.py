"""Separate finite arithmetic checker. Imports no producer modules or term fixtures."""
import math,functools
from fractions import Fraction as F
import sympy as S
import itertools

@functools.lru_cache(None)
def conway(n):
    if n<=2:return 1
    k=conway(n-1);assert 1<=k<n;return conway(k)+conway(n-k)

@functools.lru_cache(None)
def doudna(n):
    if n==1:return 1
    if n%2==0:return 2*doudna(n//2)
    return math.prod(int(S.prime(int(S.primepi(p))+1))**e for p,e in S.factorint(doudna((n+1)//2)).items())

@functools.lru_cache(None)
def enumerated(op,n):
    k=1;count=0
    while True:
        e=list(S.factorint(k).values())
        yes=sum(e)==2 if op=='semiprime_enum' else (all(v<3 for v in e) if op=='cubefree_enum' else all(v%2 for v in e))
        if yes:
            count+=1
            if count==n:return k
        k+=1

@functools.lru_cache(None)
def trees(N):
    # Euler product, rather than the producer's divisor-sum recurrence.
    a=[0,1];p=[1]+[0]*N
    for k in range(1,N):
        q=[0]*(N+1)
        for j in range(0,N+1,k):q[j]=int(S.binomial(a[k]+j//k-1,j//k))
        p=conv(p,q,N+1);a.append(p[k])
    return a[:N+1]

def conv(a,b,N):
    return [sum(a[k]*b[n-k] for k in range(max(0,n-len(b)+1),min(n+1,len(a)))) for n in range(N)]

def inv(a,N):
    r=[F(1,a[0])]
    for n in range(1,N):r.append(-sum(a[k]*r[n-k] for k in range(1,min(n+1,len(a))))/a[0])
    return r

def rational_coefficient(p,q,n):
    # Even/odd coefficient extraction: Q(x)Q(-x) is even. This uses
    # logarithmically many polynomial products, not the producer recurrence.
    p=list(map(F,p));q=list(map(F,q))
    while n:
        neg=[v*((-1)**j) for j,v in enumerate(q)]
        u=conv(p,neg,len(p)+len(neg)-1);v=conv(q,neg,2*len(q)-1)
        p=u[n%2::2] or [F(0)];q=v[::2];n//=2
        while len(p)>1 and not p[-1]:p.pop()
        while len(q)>1 and not q[-1]:q.pop()
    return p[0]/q[0]

def ordinary(x,N):
    op=x[0]
    if op=='const':return [F(x[1],x[2])]+[F(0)]*(N-1)
    if op=='n':return [F(0)]+([F(1)]+[F(0)]*(N-2) if N>1 else [])
    if op=='neg':return [-v for v in ordinary(x[1],N)]
    if op in ('add','sub','mul','div','pow'):
        a=ordinary(x[1],N)
        if op=='pow':
            e=ordinary(x[2],1)[0];assert e.denominator==1
            if e<0:a=inv(a,N)
            r=[F(1)]+[F(0)]*(N-1)
            for _ in range(abs(int(e))):r=conv(r,a,N)
            return r
        b=ordinary(x[2],N)
        if op in ('add','sub'):return [v+(1 if op=='add' else -1)*w for v,w in zip(a,b)]
        return conv(a,b if op=='mul' else inv(b,N),N)
    assert op=='call';f=x[1];a=ordinary(x[2],N)
    if f in ('sec','sech','tan','tanh'):
        den=ordinary(['call','cosh' if f in ('sech','tanh') else 'cos',x[2]],N)
        if f in ('sec','sech'):return inv(den,N)
        return conv(ordinary(['call','sinh' if f=='tanh' else 'sin',x[2]],N),inv(den,N),N)
    if f=='log':
        r=conv([(k+1)*a[k+1] for k in range(N-1)],inv(a,N),N-1)
        return [F(0)]+[r[k]/(k+1) for k in range(N-1)]
    # Ordinary coefficients and ordinary convolution, with explicit integration
    # by n. The producer works in factorial-normalized Hurwitz coefficients.
    if f=='exp':
        r=[F(1)]
        for n in range(1,N):r.append(sum(k*a[k]*r[n-k] for k in range(1,n+1))/n)
        return r
    s=[F(0)];c=[F(1)];sg=1 if f in ('sinh','cosh') else -1
    for n in range(1,N):
        sn=sum(k*a[k]*c[n-k] for k in range(1,n+1))/n
        cn=sg*sum(k*a[k]*s[n-k] for k in range(1,n+1))/n
        s.append(sn);c.append(cn)
    return s if f in ('sin','sinh') else c

class Engine:
    def __init__(self,rows):self.rows=rows;self.cache={};self.series={}
    def parent(self,r,n):
        if r['kind']=='seed':
            op=r['op']
            if op=='tau':return S.divisor_count(n)
            if op=='sigma':return S.divisor_sigma(n)
            if op=='catalan':return S.catalan(n)
            if op=='phi':return S.totient(n)
            if op=='binary_weight':return sum(map(int,format(n,'b')))
            if op=='factorial':return S.factorial(n)
            if op=='prime':return S.prime(n)
            if op=='prime_pi':return S.primepi(n)
            if op=='partition':return S.partition(n)
            if op=='omega':return S.primenu(n)
            if op=='bigomega':return S.primeomega(n)
            if op in ('valuation2','valuation3'):return S.factorint(n).get(2 if op=='valuation2' else 3,0)
            if op=='oddpart':return n//2**int(S.factorint(n).get(2,0))
            if op=='primorial':return S.primorial(n) if n else 1
            if op=='prime_sum':return sum(int(S.prime(j)) for j in range(1,n+1))
            if op=='digit_sum10':return sum(map(int,str(n)))
            if op=='digit_count10':return len(str(n))
            if op=='binary_decimal':return int(format(n,'b'))
            if op=='block_reverse':
                k=int(S.integer_log(n,2)[0]);return 2**k+2**(k+1)-1-n
            if op=='isqrt':return S.floor(S.sqrt(n))
            if op=='gray':return sum(((n//2**j+n//2**(j+1))%2)*2**j for j in range(n.bit_length()))
            if op=='next_prime':return S.nextprime(n)
            if op=='radical':return math.prod(S.factorint(n))
            if op=='prime_shift':return math.prod(int(S.nextprime(p))**e for p,e in S.factorint(n).items())
            if op=='distinct_prime_sum':return sum(S.factorint(n))
            if op=='squarefree_divisor_sum':return sum(d for d in S.divisors(n) if all(e==1 for e in S.factorint(d).values()))
            if op=='central_binomial':return S.binomial(n,n//2)
            raise AssertionError(('unimplemented independent seed',op))
        m=r['model'];op=m.get('op',m.get('family'))
        if op=='necklaces':
            b=m['params']['b']
            if n==0:return 1
            total=sum(b**math.gcd(n,k) for k in range(n))
            if m['params']['bracelet']:
                for shift in range(n):
                    unseen=set(range(n));cycles=0
                    while unseen:
                        j=unseen.pop();cycles+=1;unseen.discard((shift-j)%n)
                    total+=b**cycles
                assert total%(2*n)==0;return total//(2*n)
            assert total%n==0;return total//n
        if op=='rooted_trees':return trees(max(150,n))[n]
        if op=='legendre_periodic':return S.legendre_symbol(n%m['params']['p'],m['params']['p'])
        if op=='rounded_root_power':
            p=m['params'];a=p['b']**n;v,exact=S.integer_nthroot(a,p['k'])
            if p['mode']=='down':return v
            if p['mode']=='up':return v+(not exact)
            return v+((2*v+1)**p['k']<=2**p['k']*a)
        if op=='power_sum_enum':
            p=m['params'];index=n-r['offset'];h=p['k']-1
            while True:
                values=sorted(p['b']**h+sum(p['b']**j for j in c) for c in itertools.combinations(range(h),p['k']-1))
                if index<len(values):return values[index]
                index-=len(values);h+=1
        if op=='hofstadter_conway':return conway(n)
        if op=='doudna':return doudna(n)
        if op=='reverse':assert m['base']==10;return int(str(n)[::-1])
        if op=='digit_count':
            assert m['base']==2
            if n==0 and m.get('zero_empty'):return 0
            return format(n,'b').count(str(m['digit']))
        if op in ('semiprime_enum','cubefree_enum'):return enumerated(op,n)
        if op=='enumerate':assert m['predicate']=='exp_odd';return enumerated('exp_odd',n)
        if op=='binary_prime_product':return math.prod(int(S.prime(j+1)) for j,b in enumerate(reversed(format(n,'b'))) if b=='1')
        if op=='binary_weighted_positions':return sum(j+1 for j,b in enumerate(reversed(format(n,'b'))) if b=='1')
        if op=='prime_shift_down':return math.prod(int(S.prevprime(p))**e for p,e in S.factorint(n).items() if p>2)
        if op=='prime_shift_half':return (math.prod(int(S.nextprime(p))**e for p,e in S.factorint(n).items())+1)//2
        if op=='pascal_flat':
            row=0
            while (row+1)*(row+2)//2<=n:row+=1
            return S.binomial(row,n-row*(row+1)//2)
        if op=='unitary_sigma':return sum(d for d in S.divisors(n) if math.gcd(d,n//d)==1)
        if op=='unitary_filter':assert m['predicate']=='even';return math.prod(p**e for p,e in S.factorint(n).items() if e%2==0)
        if op=='arith_derivative_reduced':
            fs=S.factorint(n);rad=math.prod(fs);return sum(e*(rad//p) for p,e in fs.items())
        if op=='distinct_partitions':
            a=[1]+[0]*n
            for k in range(1,n+1,2):
                for j in range(k,n+1):a[j]+=a[j-k]
            return a[n]
        if op=='partition_total_parts':return sum(S.divisor_count(k)*S.partition(n-k) for k in range(1,n+1))
        if op=='arithmetic_derivative':return sum(e*(n//p) for p,e in S.factorint(n).items()) if n>1 else 0
        if op=='gpf':return max(S.factorint(n),default=1)
        if op=='square_floor':return math.isqrt(n)**2
        if op=='prime_digit_sum':return sum(map(int,str(S.prime(n))))
        if op=='kempner':
            if n==1:return 1
            v=1
            for k in range(1,n+1):
                v=v*k%n
                if v==0:return k
        raise AssertionError(('unimplemented independent parent',op))
    def value(self,i,n):
        if (i,n) in self.cache:return self.cache[i,n]
        r=self.rows[i];assert n>=r['offset'];kind=r['kind']
        if kind in ('seed','legacy','inherited_named','inherited_arithmetic'):v=self.parent(r,n)
        elif kind=='recurrence':
            a=self.series.setdefault(i,list(r['initial_values']))
            while len(a)<=n-r['offset']:
                j=r['offset']+len(a);v=self.expr(r['ast'],j);assert v.denominator==1;a.append(int(v));self.cache[i,j]=int(v)
            v=a[n-r['offset']]
        elif kind=='rational':
            v=rational_coefficient(r['p'],r['q'],n-r['offset'])
        elif kind=='egf':
            stop=max(n,r['offset']+r['checked_terms']-1);N=r['stride']*stop+1
            cs=ordinary(r['egf_ast'],N)
            for j in range(r['offset'],stop+1):
                z=cs[r['stride']*j]*math.factorial(r['stride']*j);assert z.denominator==1;self.cache[i,j]=z.numerator
            return self.cache[i,n]
        else:v=self.expr(r['ast'],n)
        v=F(v);assert v.denominator==1;self.cache[i,n]=v.numerator;return v.numerator
    def expr(self,x,n,k=None):
        op=x[0]
        if op=='const':return F(x[1],x[2])
        if op=='n':return F(n)
        if op=='k':assert k is not None;return F(k)
        if op=='ref':return F(self.value(x[1],int(self.expr(x[2],n,k))))
        if op=='sum':return sum((self.expr(x[3],n,j) for j in range(x[1],(n+x[2])//(x[4] if len(x)==5 else 1)+1)),F(0))
        a=[self.expr(v,n,k) for v in (x[2:] if op=='call' else x[1:])]
        if op=='neg':return -a[0]
        if op=='add':return a[0]+a[1]
        if op=='sub':return a[0]-a[1]
        if op=='mul':return a[0]*a[1]
        if op=='div':return a[0]/a[1]
        if op=='mod':return a[0]%a[1]
        if op=='pow':assert a[1].denominator==1;return a[0]**int(a[1])
        assert op=='call';f=x[1];v=[S.Rational(z.numerator,z.denominator) for z in a]
        funcs={'binomial':S.binomial,'factorial':S.factorial,'floor':S.floor,'ceil':S.ceiling,'abs':abs,'min':min,'max':max,'gcd':S.gcd,'lcm':S.lcm,'isqrt':lambda x:S.floor(S.sqrt(x)),'fib':S.fibonacci,'catalan':S.catalan,'sigma':S.divisor_sigma,'phi':S.totient,'mu':S.mobius,'omega':S.primenu,'bigomega':S.primeomega}
        z=funcs[f](*v);return F(int(S.numer(z)),int(S.denom(z)))
