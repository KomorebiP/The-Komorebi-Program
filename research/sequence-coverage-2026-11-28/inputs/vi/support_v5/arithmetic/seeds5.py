# Author: Komorebi P.
"""Exact named arithmetic anchors with separate direct-definition controls."""
import math,json,sqlite3,argparse,time,hashlib
from pathlib import Path
from functools import lru_cache
from collections import Counter
ROOT=Path(__file__).resolve().parent
def canon(x):return json.dumps(x,sort_keys=True,separators=(',',':'))
def sha(p):
    with open(p,'rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
@lru_cache(None)
def factor(n):
    assert 1<=n<=10**10
    d=2;v=[]
    while d*d<=n:
        e=0
        while n%d==0:n//=d;e+=1
        if e:v.append((d,e))
        d=3 if d==2 else d+2
    if n>1:v.append((n,1))
    return tuple(v)
def prime_test(n):return n>=2 and factor(n)==((n,1),)
@lru_cache(None)
def prime(k):
    assert 1<=k<=10000
    p=1 if k==1 else prime(k-1)
    while True:
        p+=1
        if prime_test(p):return p
@lru_cache(None)
def pi(p):return sum(prime_test(x) for x in range(2,p+1))
def primorial(k):return math.prod(prime(j) for j in range(1,k+1))
def divisors(n):
    z=[1]
    for p,e in factor(n):z=[x*p**j for x in z for j in range(e+1)]
    return sorted(z)
@lru_cache(None)
def partition(n):
    a=[1]+[0]*n
    for p in range(1,n+1):
        for j in range(p,n+1):a[j]+=a[j-p]
    return a[n]
@lru_cache(None)
def distinct_partitions(n):
    a=[1]+[0]*n
    for p in range(1,n+1):
        for j in range(n,p-1,-1):a[j]+=a[j-p]
    return a[n]
@lru_cache(None)
def stern(n):return n if n<2 else stern(n//2) if n%2==0 else stern(n//2)+stern(n//2+1)
@lru_cache(None)
def multpart(n,lo=2):
    if n==1:return 1
    return sum(multpart(n//d,d) for d in divisors(n) if d>=lo)
@lru_cache(None)
def leastdiv(n):
    assert 1<=n<=10000
    best=1<<(n-1)
    def walk(left,k,prev,val):
        nonlocal best
        if left==1:best=min(best,val);return
        for d in divisors(left):
            e=d-1
            if d<2 or e>prev:continue
            q=val*prime(k)**e
            if q>=best:continue
            walk(left//d,k+1,e,q)
    walk(n,1,n-1,1);return best
def order(a,m):
    if m==1:return 1
    assert math.gcd(a,m)==1 and m<=20000
    y=a%m;k=1
    while y!=1:y=y*a%m;k+=1;assert k<=m
    return k
def predicate(op,n):
    f=factor(n);e=[v for p,v in f]
    if op=='semiprime_enum':return sum(e)==2
    if op=='three_almost_prime_enum':return sum(e)==3
    if op=='cubefree_enum':return all(x<3 for x in e)
    if op=='nonsquarefree_enum':return any(x>=2 for x in e)
    if op=='powerful_enum':return all(x>=2 for x in e)
    if op=='perfect_power_enum':return n==1 or math.gcd(*e)>=2
    if op in ('seven_smooth_enum','three_smooth_enum'):return all(p<=(7 if op=='seven_smooth_enum' else 3) for p,x in f)
    if op=='nonprime_enum':return not prime_test(n)
    if op=='signature_min_enum':return n==math.prod(prime(j+1)**x for j,x in enumerate(sorted(e,reverse=True)))
    raise ValueError(op)
ENUM={x for x in ['semiprime_enum','three_almost_prime_enum','cubefree_enum','nonsquarefree_enum','powerful_enum','perfect_power_enum','seven_smooth_enum','three_smooth_enum','nonprime_enum','signature_min_enum']}
ENUM_CACHE={}
def enum_term(op,k):
    assert 1<=k<=20000
    a=ENUM_CACHE.setdefault(op,[]);n=a[-1]+1 if a else 1
    while len(a)<k:
        assert n<=2000000,'enumeration budget'
        if predicate(op,n):a.append(n)
        n+=1
    return a[k-1]
@lru_cache(None)
def value(op,n):
    assert n>=0
    if op in ENUM:return enum_term(op,n)
    if op=='one_then_primes':return 1 if n==1 else prime(n-1)
    if op=='prime_le':
        while not prime_test(n):n-=1
        return n
    if op=='prime_ge':
        n=max(2,n)
        while not prime_test(n):n+=1
        return n
    if op=='primorial_exp':
        z=1;j=1
        while n:n,d=divmod(n,prime(j));z*=prime(j)**d;j+=1
        return z
    if op=='doudna':
        n-=1;j=1;z=1
        while n:
            n,b=divmod(n,2)
            if b:z*=prime(j)
            else:j+=1
        return z
    if op=='binary_prime_product':return math.prod(prime(j+1) for j in range(n.bit_length()) if n>>j&1)
    if op=='stern':return stern(n)
    if op=='distinct_partitions':return distinct_partitions(n)
    if op=='factorial_bigomega':return sum(sum(e for p,e in factor(j)) for j in range(1,n+1))
    if op=='lcm_prefix':return math.lcm(*range(1,n+1))
    if op=='double_factorial':return math.prod(range(n,0,-2))
    if op=='divisor_summatory':return sum(n//k for k in range(1,n+1))
    if op=='square_indicator':return int(math.isqrt(n)**2==n)
    if op=='involutions':
        a,b=1,1
        for j in range(2,n+1):a,b=b,b+(j-1)*a
        return b if n else a
    if op=='motzkin':
        a=[1]
        for j in range(1,n+1):a.append(a[-1]+sum(a[k]*a[j-2-k] for k in range(j-1)))
        return a[n]
    if op=='two_odd_order':return order(2,2*n+1)
    if op=='least_divisor_count':return leastdiv(n)
    if n==0:
        assert op in ('arithmetic_derivative','pi_derivative');return 0
    f=factor(n);ps=[p for p,e in f];es=[e for p,e in f]
    if op=='gpf':return max(ps,default=1)
    if op=='lpf':return min(ps,default=1)
    if op=='signature_min':return math.prod(prime(j+1)**e for j,e in enumerate(sorted(es,reverse=True)))
    if op=='max_exponent':return max(es,default=0)
    if op in ('arithmetic_derivative','pi_derivative'):return sum(e*(n//p)*(1 if op=='arithmetic_derivative' else pi(p)) for p,e in f)
    if op=='squarefree_kernel':return math.prod(p for p,e in f if e%2)
    if op=='prime_shift_down':return math.prod(prime(pi(p)-1)**e for p,e in f if p>2)
    if op=='unary_factorization':
        d=dict(f);z=0
        for j in range(pi(max(ps,default=1)),0,-1):
            e=d.get(prime(j),0);z=(z<<e)+(1<<e)-1
            if j>1:z*=2
        return z
    if op=='prime_index_sum':return sum(pi(p)*e for p,e in f)
    if op=='unitary_sigma':return math.prod(p**e+1 for p,e in f)
    if op=='primorial_inflation':return math.prod(primorial(pi(p))**e for p,e in f)
    if op=='gpf_index':return pi(max(ps,default=1))
    if op=='lpf_index':return pi(min(ps,default=1))
    if op=='oddpart_index':return ((n>>dict(f).get(2,0))+1)//2
    if op=='prime_index_binary_weight':return sum(e*(1<<(pi(p)-1)) for p,e in f)
    if op=='prime_shadow':return math.prod(prime(e) for p,e in f)
    if op=='unitary_phi':return math.prod(p**e-1 for p,e in f)
    if op=='divisor_product':return math.prod(divisors(n))
    if op=='primorial_log':return sum(e*primorial(pi(p)-1) for p,e in f)
    if op=='unit_group_exponent':return math.lcm(*(order(x,n) for x in range(1,n+1) if math.gcd(x,n)==1))
    if op=='multiplicative_partitions':return multpart(n)
    if op=='abelian_groups':return math.prod(partition(e) for p,e in f)
    if op=='powerful_part':return math.prod(p**e for p,e in f if e>1)
    if op=='upper_middle_divisor':return next(d for d in divisors(n) if d*d>=n)
    if op=='unitary_prime_count':return sum(e==1 for p,e in f)
    raise ValueError(op)

# Independent SymPy factorization, followed by separate definition-level checks.
def independent(op,n):
    import sympy as sp
    fac={int(p):int(e) for p,e in sp.factorint(n if n else 1).items()};P=sorted(fac);E=list(fac.values())
    nth=lambda k:int(sp.prime(k));rank=lambda p:int(sp.primepi(p));pp=lambda k:math.prod(nth(j) for j in range(1,k+1))
    if op in ENUM:
        # The independently factored membership interval is checked once in audit().
        return None
    if op=='gpf':return max(P,default=1)
    if op=='lpf':return min(P,default=1)
    if op=='signature_min':return min((math.prod(nth(j+1)**e for j,e in enumerate(v)) for v in __import__('itertools').permutations(E)),default=1)
    if op=='primorial_exp':
        w=1;z=1;j=1
        while w<=n:
            p=nth(j);d=(n//w)%p;z*=p**d;w*=p;j+=1
        return z
    if op in ('arithmetic_derivative','pi_derivative'):
        if n<2:return 0
        p=min(P);return p*independent(op,n//p)+(n//p)*(1 if op=='arithmetic_derivative' else rank(p))
    if op=='max_exponent':
        return max((max(k for k in range(1,n.bit_length()+1) if n%(p**k)==0) for p in P),default=0)
    if op=='doudna':
        if n==1:return 1
        if n%2==0:return 2*independent(op,n//2)
        f=sp.factorint(independent(op,(n+1)//2));return math.prod(nth(rank(int(p))+1)**int(e) for p,e in f.items())
    if op=='distinct_partitions':
        a=[1]+[0]*n
        for p in range(1,n+1,2):
            for k in range(p,n+1):a[k]+=a[k-p]
        return a[n]
    if op=='unary_factorization':
        if n==1:return 0
        if n%2==0:return 1+2*independent(op,n//2)
        return 2*independent(op,math.prod(nth(rank(p)-1)**e for p,e in fac.items()))
    if op=='squarefree_kernel':return next(d for d in range(1,n+1) if n%d==0 and math.isqrt(n//d)**2==n//d)
    if op=='prime_shift_down':return math.prod(int(sp.prevprime(p))**e for p,e in fac.items() if p>2)
    if op=='stern':
        x,y=0,1
        for b in bin(n)[2:]:
            if b=='0':x,y=x,x+y
            else:x,y=x+y,y
        return x
    if op=='binary_prime_product':return math.prod(nth(j+1) for j,b in enumerate(reversed(bin(n)[2:])) if b=='1')
    if op=='prime_index_sum':return sum(rank(p)*e for p,e in fac.items())
    if op=='factorial_bigomega':return sum(n//(p**k) for p in sp.primerange(2,n+1) for k in range(1,n.bit_length()+1) if p**k<=n)
    if op=='lcm_prefix':return math.prod(max([p**k for k in range(1,n.bit_length()+1) if p**k<=n]) for p in sp.primerange(2,n+1))
    if op=='unitary_sigma':return sum(d for d in range(1,n+1) if n%d==0 and math.gcd(d,n//d)==1)
    if op=='unitary_phi':return sum((-1)**len(sp.factorint(d))*(n//d) for d in range(1,n+1) if n%d==0 and math.gcd(d,n//d)==1)
    if op=='primorial_inflation':return math.prod(pp(rank(p))**e for p,e in fac.items())
    if op=='gpf_index':return rank(max(P,default=1))
    if op=='lpf_index':return rank(min(P,default=1))
    if op=='oddpart_index':
        while n%2==0:n//=2
        return (n+1)//2
    if op=='prime_index_binary_weight':return sum(e*2**(rank(p)-1) for p,e in fac.items())
    if op=='prime_shadow':return math.prod(nth(e) for e in E)
    if op=='one_then_primes':return 1 if n==1 else nth(n-1)
    if op=='divisor_product':
        d=int(sp.divisor_count(n));return n**(d//2)*(math.isqrt(n) if d%2 else 1)
    if op=='double_factorial':return math.factorial(n)//(2**(n//2)*math.factorial(n//2)) if n%2 else 2**(n//2)*math.factorial(n//2)
    if op=='primorial_log':return sum(e*pp(rank(p)-1) for p,e in fac.items())
    if op=='divisor_summatory':return sum(sum(j%d==0 for d in range(1,j+1)) for j in range(1,n+1))
    if op=='square_indicator':return int(n in {k*k for k in range(n+1)})
    if op=='unit_group_exponent':return next(k for k in range(1,max(2,n+1)) if all(pow(x,k,n)==1%n for x in range(1,n+1) if math.gcd(x,n)==1))
    if op=='multiplicative_partitions':
        def rec(left,low):
            if left==1:return [()]
            return [(d,)+t for d in range(low,left+1) if left%d==0 for t in rec(left//d,d)]
        return len(rec(n,2))
    if op=='prime_le':return int(sp.prevprime(n+1))
    if op=='prime_ge':return int(sp.nextprime(max(1,n-1)))
    if op=='involutions':return sum(math.factorial(n)//(2**k*math.factorial(k)*math.factorial(n-2*k)) for k in range(n//2+1))
    if op=='abelian_groups':return math.prod(int(sp.partition(e)) for e in E)
    if op=='powerful_part':return n//math.prod(p for p,e in fac.items() if e==1)
    if op=='motzkin':return sum(math.comb(n,2*k)*math.comb(2*k,k)//(k+1) for k in range(n//2+1))
    if op=='two_odd_order':return 1 if n==0 else int(sp.n_order(2,2*n+1))
    if op=='upper_middle_divisor':return n//max(d for d in range(1,math.isqrt(n)+1) if n%d==0)
    if op=='unitary_prime_count':return sum(1 for p in sp.primerange(2,n+1) if n%p==0 and math.gcd(p,n//p)==1)
    if op=='least_divisor_count':
        def mp(left,low=2):
            if left==1:yield [];return
            for d in range(low,left+1):
                if left%d==0:
                    for rest in mp(left//d,d):yield [d]+rest
        return min(math.prod(nth(j+1)**(d-1) for j,d in enumerate(reversed(ds))) for ds in mp(n))
    raise ValueError(op)

def audit(source):
    import sympy as sp
    t0=time.time();c=sqlite3.connect('file:'+str(Path(source).resolve())+'?mode=ro',uri=True);records=json.loads((ROOT/'anchor_specifications.json').read_text());base=set(json.loads((ROOT.parent/'baseline_ids.json').read_text()));new=[];ct=Counter();fail=[]
    for r in records:
        i=r['id'];m=r['model'];op=m['op'];o=r['offset'];v=r['terms']
        q=c.execute('select name,offset_first,terms,sha256,keywords from sequence where id=?',(i,)).fetchone();assert q==(r['name'],o,','.join(map(str,v)),r['source_sha256'],r['keywords']),(i,'source binding')
        if r['source_kind']=='formula':assert c.execute('select body from formula where id=? and line=?',(i,r['line'])).fetchone()==(r['source_body'],)
        try:
            z=[value(op,o+j) for j in range(len(v))];assert z==v,(i,'primary',z[:15],v[:15])
            if op in ENUM:
                w=[]
                for n in range(1,v[-1]+1):
                    f=sp.factorint(n);ex=list(f.values());p=list(f)
                    yes={'semiprime_enum':sum(ex)==2,'three_almost_prime_enum':sum(ex)==3,'cubefree_enum':all(e<3 for e in ex),'nonsquarefree_enum':any(e>=2 for e in ex),'powerful_enum':all(e>=2 for e in ex),'perfect_power_enum':n==1 or math.gcd(*ex)>=2,'seven_smooth_enum':all(q<=7 for q in p),'three_smooth_enum':all(q<=3 for q in p),'nonprime_enum':not sp.isprime(n),'signature_min_enum':n==math.prod(int(sp.prime(j+1))**int(e) for j,e in enumerate(sorted(ex,reverse=True)))}[op]
                    if yes:w.append(n)
                assert w==v,(i,'independent enumeration')
            else:
                w=[independent(op,o+j) for j in range(len(v))];assert w==v,(i,'independent',w[:15],v[:15])
            assert all(x>=m['lower'] for x in v)
            ct['anchors']+=1;ct['source_coefficients']+=len(v);ct['independent_source_coefficients']+=len(v)
            if i not in base:new.append(r)
            print('PASS',i,op,len(v),'new' if i not in base else 'inherited',flush=True)
        except (AssertionError,ValueError,ZeroDivisionError) as e:fail.append({'id':i,'op':op,'error':str(e)});print('FAIL',fail[-1],flush=True)
    accepted=[r for r in records if r['id'] not in {x['id'] for x in fail}]
    (ROOT/'anchor_models.json').write_text(canon(accepted)+'\n');(ROOT/'admissions.json').write_text(canon(new)+'\n')
    receipt=dict(status='PASS' if not fail else 'PASS_WITH_REJECTIONS',admitted=len(new),reused_covered_anchors=len(accepted)-len(new),counts=dict(ct),failed=fail,source_sha256=sha(source),specifications_sha256=sha(ROOT/'anchor_specifications.json'),elapsed_seconds=time.time()-t0,assertion_tested='All archived source coefficients and separate definition-level computations for each accepted explicitly specified arithmetic model; accepted enumerators also tested for completeness through the last source value.')
    (ROOT/'verification_receipt.json').write_text(canon(receipt)+'\n');print(canon(receipt))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--source',type=Path,default=ROOT.parent/'source_excerpt.sqlite');a=p.parse_args();audit(a.source)
