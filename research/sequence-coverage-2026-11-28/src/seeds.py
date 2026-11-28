"""Exact elementary seed constructions, never archived term lookup."""
from functools import lru_cache
from math import comb,factorial,gcd,isqrt,prod
from expressions import factors,fib,need
@lru_cache(None)
def primes_to(n):
    need(n<=200000,'prime sieve cap');a=bytearray(b'\x01')*(n+1)
    if n>=0:a[0]=0
    if n>=1:a[1]=0
    for p in range(2,isqrt(n)+1):
        if a[p]:a[p*p:n+1:p]=b'\0'*((n-p*p)//p+1)
    return tuple(i for i in range(2,n+1) if a[i])
def prime(k):
    need(1<=k<=10000,'prime index cap');bound=max(16,16*k)
    while True:
        ps=primes_to(bound)
        if len(ps)>=k:return ps[k-1]
        bound*=2
@lru_cache(None)
def partition(n):
    need(n<=2000,'partition argument cap');a=[1]+[0]*n
    for k in range(1,n+1):
        for j in range(k,n+1):a[j]+=a[j-k]
    return a[n]
def value(op,n):
    need(n>=0,'seed index domain')
    if op in ('valuation2','valuation3','oddpart'):
        need(n>=1,'positive valuation domain');p=3 if op=='valuation3' else 2;e=0;t=n
        while t%p==0:t//=p;e+=1
        return t if op=='oddpart' else e
    if op in ('primorial','prime_sum'):
        values=[prime(j) for j in range(1,n+1)]
        return prod(values) if op=='primorial' else sum(values)
    if op in ('digit_sum10','digit_count10','binary_decimal'):
        b=2 if op=='binary_decimal' else 10;digits=[];t=n
        while t:t,d=divmod(t,b);digits.append(d)
        if op=='digit_sum10':return sum(digits)
        if op=='digit_count10':return max(1,len(digits))
        return sum(d*10**j for j,d in enumerate(digits))
    if op=='block_reverse':
        need(n>=1,'positive block domain');return 3*2**(n.bit_length()-1)-1-n
    if op=='isqrt':return isqrt(n)
    if op=='gray':return n^(n>>1)
    if op=='next_prime':
        need(n<=200000,'next-prime argument cap');t=n+1
        while t<=200000:
            if t>=2 and all(t%p for p in range(2,isqrt(t)+1)):return t
            t+=1
        need(False,'next-prime search cap')
    if op in ('radical','prime_shift','distinct_prime_sum','squarefree_divisor_sum'):
        need(n>=1,'positive arithmetic seed domain');fs=factors(n)
        if op=='radical':return prod(p for p,e in fs)
        if op=='distinct_prime_sum':return sum(p for p,e in fs)
        if op=='squarefree_divisor_sum':return prod(p+1 for p,e in fs)
        return prod(prime(len(primes_to(p))+1)**e for p,e in fs)
    if op=='central_binomial':return comb(n,n//2)
    if op=='prime':return prime(n)
    if op=='prime_pi':return len(primes_to(n))
    if op=='partition':return partition(n)
    if op=='factorial':return factorial(n)
    if op=='binary_weight':return n.bit_count()
    if op=='catalan':return comb(2*n,n)//(n+1)
    if op=='fib':return fib(n)
    fs=factors(n)
    if op=='sigma':return prod((p**(e+1)-1)//(p-1) for p,e in fs)
    if op=='tau':return prod(e+1 for p,e in fs)
    if op=='phi':return prod(p**(e-1)*(p-1) for p,e in fs)
    if op=='omega':return len(fs)
    if op=='bigomega':return sum(e for p,e in fs)
    raise ValueError(op)

# These are recovered baseline labels, not new admissions. The exact pinned
# source names and hashes are exported with each model before it is used.
SPECS={5:('tau',1,1),10:('phi',1,1),40:('prime',1,2),41:('partition',0,1),720:('prime_pi',1,0),120:('binary_weight',0,0),203:('sigma',1,1),1221:('omega',1,0),1222:('bigomega',1,0),142:('factorial',0,1),108:('catalan',0,1)}
