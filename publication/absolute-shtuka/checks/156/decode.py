"""Komorebi P. Decode the character from the path cover without cyclic data."""
from pathlib import Path
from math import comb
import json,sys
if not __debug__:raise RuntimeError('Enable assertions')
ROOT=Path(__file__).resolve().parent

def decode(j,n=128):
    """Recover the reduced polynomial and a square witness from Q_j."""
    assert n>2*(2*j+1) and n&(n-1)==0
    def shift(v,k):
        k%=2*n
        if k>=n:return [-a for a in shift(v,k-n)]
        return [-a for a in v[n-k:]]+v[:n-k]
    def add(v,w,c=1):return [a+c*b for a,b in zip(v,w)]
    def divide(v):
        assert sum(v)%2==0
        r=[0]*n;r[-1]=-sum(v)//2
        for k in range(n-1,0,-1):r[k-1]=v[k]+r[k]
        return r
    def times(a,b):
        r=[0]*n
        for i,c in enumerate(a):
            if c:r=add(r,shift(b,i),c)
        return r
    def order(v):
        for l in range(2*n+1):
            if sum(v)&1:return l
            v=divide(v)
        return 2*n+1

    unit=[1]+[0]*(n-1)
    Q=unit[:]
    # First row of the inverse power of xy in characteristic two.
    A,B=1,0
    for i in range(n):
        if ((B if j&1 else A)>>(j//2))&1:
            a=2*i+(j&1)
            assert a>1
            for b in (0,1):Q=add(shift(Q,b),shift(Q,a),-1)
        A,B=A^(B<<1),A^B^(B<<1)
    v=0
    while not sum(Q)&1:
        assert any(Q)
        Q=divide(Q);v+=1
    assert v%2==0
    twist=int(order(add(Q,unit,-1))==1)
    Q=shift(Q,twist)
    pi=[unit]
    for _ in range(n-1):pi.append(add(shift(pi[-1],1),pi[-1],-1))
    # Invariant: Q * D(P) = root^2 up to the next error.
    target=Q[:];root=unit[:];bits=[0];coeffs=[];last=1
    while True:
        l=order(add(target,times(root,root),-1))
        assert l>last,(j,l,last)
        if l>2*n:break
        last=l
        if l<2*n and l%2==0:
            bits.append(l//2)
            root=add(root,pi[l//2])
        else:
            d=2*n-l
            assert 0<=d<n and (d==0 or d%2)
            coeffs.append(d)
            delta=[4*x for x in Q]
            for _ in range(d):delta=divide(delta)
            target=add(target,delta)
    return dict(j=j,n=n,twist=twist,order=v,AS=sorted(coeffs),root=bits,precision=l)

def run():
    # Finish all path calculations before loading the comparison answers.
    results=[decode(j) for j in range(1,32)]
    sys.path.insert(0,str(ROOT.parent/'155'))
    import checks
    ref={r['m']:r['AS'] for r in json.loads((ROOT/'uniform.json').read_text())['pairs']}
    for row in results:
        j=row['j']; m=j//(j&-j)
        digits=row['AS']; n=row['n']
        assert row['twist']==0
        h=2*((max(digits)+1)//2)
        assert checks.verify_witness(j,digits,h+row['order'],row['root'],n)==2*n+1
        assert digits==ref[m] and max(digits)==2*m+3 and 4*j+2>max(digits)
    return results
if __name__=='__main__':print(json.dumps(run(),indent=2,sort_keys=True))
