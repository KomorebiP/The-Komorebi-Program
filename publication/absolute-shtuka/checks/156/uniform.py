"""Komorebi P. Independent finite controls on the uniform square-class proof."""
from pathlib import Path
from math import comb
import json,sys
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'155'))
import checks as old
if not __debug__:raise RuntimeError("Run with assertions enabled.")

# Little-endian polynomials over F_2. Negative exponents are shifted by N+2.
def mul(a,b):
    if not a or not b:return 0
    acc=0
    while a:
        term=a&-a
        acc^=b<<(term.bit_length()-1)
        a-=term
    return acc
def divide(a,b,bound):
    assert b&1
    r=0
    for i in range(bound+1):
        if a>>i&1:
            r|=1<<i
            a^=b<<i
    assert a% (1<<(bound+1))==0
    return r
def exponents(bits,shift):
    return [k for k in range(shift+1) if bits>>(shift-k)&1]
def principal(N,a):
    # x=(1+u)^a. Compute each of the two terms by long division.
    x=sum((comb(a,k)&1)<<k for k in range(a+1))
    d=(x^1)>>1
    d2=mul(d,d)
    return (divide(x,d2,N+2),divide(mul(x,mul(x,x))<<(N-2),mul(d2,d2),N+2))
def odd(k):return k//(k&-k) if k else 0
def collapse(es):
    answer=set()
    for k in es:answer.symmetric_difference_update({odd(k)})
    return sorted(answer)
def pair(N,m):
    r=(m-1)//2
    s,t=0,1
    e=[]
    for _ in range(2*N):
        e.append((s>>r)&1)
        s,t=t,(t<<1)^s
    assert e==e[:N//2]*4 and not e[0]
    assert all(e[j]==e[-j] for j in range(len(e)))
    arow=[]
    def W(a):return comb(a+m,2*m)+comb(a+m-1,2*m)
    for a in range(1,N//2,2):
        j=(a-1)//2
        assert W(a)%4==W(N-a)%4==W(N+a)%4
        assert W(a)%2==e[j]^e[(N-a-1)//2]
        if W(a)%2:arow.append(a)
    return arow
def normal(N,m,cache):
    xs=pair(N,m)
    p,c=0,0
    for a in xs:
        if (N,a) not in cache:cache[N,a]=principal(N,a)
        v,w=cache[N,a]
        p^=v;c^=w
    raw=exponents(p^c,N+2)
    return dict(m=m,N=N,selected=xs,principal=raw,AS=collapse(raw))
def factor(N,a):
    # In Z[X]/(X^(2N)+1), E=X, t=X-1, x=X^a, y=x-1, c=X^N-1.
    # Keep integers, clear all denominators, compute order by Taylor expansion.
    e=2*N
    def mon(j):return {j%e:(-1)**(j//e)}
    def add(A,B):
        d=dict(A)
        for k,b in B.items():d[k]=d.get(k,0)+b
        return {k:v for k,v in d.items() if v}
    def scale(A,k):return {i:k*v for i,v in A.items()}
    def product(*items):
        d=mon(0)
        for A in items:
            b={}
            for i,v in d.items():
                for j,w in A.items():
                    k=(i+j)%e
                    b[k]=b.get(k,0)+v*w*(-1 if i+j>=e else 1)
            d={k:v for k,v in b.items() if v}
        return d
    def order(A):
        val=10**8
        for k in range(e):
            if k>=val:break
            r=sum(v*comb(j,k) for j,v in A.items() if j>=k)
            if r:val=min(val,e*((r&-r).bit_length()-1)+k)
        return val
    one=mon(0);minus=scale(one,-1)
    y=add(mon(a),minus);c=add(mon(N),minus)
    w={i:comb(N,i)*(-1)**(N-i) for i in range(N+1)}
    y2=product(y,y);y4=product(y2,y2)
    den=product(add(mon(2*a),minus),y2,w,y4,y4)
    left=product(add(mon(2*a),one),y2,w,y4,y4)
    h=add(y,c);g=add(y2,scale(one,2))
    core=add(product(w,y4),scale(add(product(mon(a),y2),product(mon(3*a),w)),4))
    right=product(add(mon(2*a),minus),h,h,core,g,g)
    assert order(den)==N+12
    v=order(add(left,scale(right,-1)))-order(den)
    assert v>2*e,(N,a,v)
    return v-2*e

def run():
    saved=json.loads((ROOT.parent/'155/finite.json').read_text('utf8'))
    cache={};comparisons=[];higher=[]
    prior={row['m']:row for row in saved['level128']+saved['level256']}
    for m in range(1,64,2):
        N=1<<(4*m).bit_length()
        first=normal(N,m,cache);second=normal(2*N,m,cache)
        assert first['principal']==second['principal'],(m,first,second)
        if m<=23:
            assert first['AS']==prior[m]['AS'] and first['principal']==prior[m]['nonpositive'],(first,prior[m])
            comparisons.append(m)
        higher.append(first)
    # Omit the j=1 term deliberately. The class must change.
    bad=collapse(exponents(principal(8,1)[0]^principal(8,3)[0],10))
    assert bad==[0,1,5] and higher[0]['AS']==[1,5]
    controls={}
    for N in (8,16,32,64,128):
        vals=[factor(N,a) for a in range(1,N//2,2)]
        controls[N]=dict(count=len(vals),min_excess=min(vals))
    fresh=[]
    for m in (25,27,29,31):
        row=higher[m//2]
        AS,raw=old.beta(m)
        assert AS==row['AS'] and raw==row['principal'],(row,AS,raw)
        depth,results=old.squareclass(128,m,AS)
        val,s=results[0]
        assert val==257 and depth%2==0
        assert old.verify_witness(m,AS,depth,s,128)==257
        fresh.append(dict(m=m,AS=AS,valuation=depth,root=s))
    return dict(matched_old=comparisons,pairs=higher,one_factor=controls,deleted_term=bad,independent_shell_and_root=fresh)
if __name__=='__main__':print(json.dumps(run(),sort_keys=True,indent=2))
