"""SUT-01 source-oriented exact modular endpoint union, with projection guards."""
import argparse,hashlib,json,time
from pathlib import Path
PINS={'lane-index.json':'2469c06edbd5bc8a88607cb27e42690a32a70421cff51fd35933a380a5c4b2c7','modular-membership-index.json':'698f95338382fef1c9f5682f9d3b2ba5f8478f8c66b083aca95051f79ce503d5'}
PRIMES=[2,3,5,7]
def load(folder):
    values=[]
    for name,digest in PINS.items():
        raw=(Path(folder)/name).read_bytes()
        if hashlib.sha256(raw).hexdigest()!=digest:raise ValueError('Changed predecessor index: '+name)
        values.append(json.loads(raw))
    lane,mod=values
    assert [r[0] for r in lane['labels']]==mod['ids'] and len(mod['ids'])==41013
    return lane,mod
def masks(keys):
    out={}
    for i,k in enumerate(keys):out[k]=out.get(k,0)|(1<<i)
    return out
def merge(bits):
    ans=0
    for b in bits:ans|=b
    return ans
def calculate(lane,mod):
    labels=lane['labels'];n=len(labels);allbits=(1<<n)-1;moduli=sorted(map(int,mod['moduli']))
    val=masks(r[2] for r in labels);height=masks(r[3] for r in labels);rad=masks(r[5] for r in labels)
    crows={v:val.get(None,0)|merge(bits for w,bits in val.items() if v is not None and w is not None and w>=v) for v in val}
    lower={h:merge(bits for k,bits in height.items() if k<=h) for h in height}
    packet=[merge(rad.get(t,0) for t in edges) for edges in lane['radicalTargetsBySourceGroup']]
    components={}
    for pp,info in mod['prime_powers'].items():
        grouped=masks(info['classes']);components[int(pp)]=[merge(grouped.get(t,0) for t in targets) for targets in info['targets']]
    cache={m:{} for m in moduli};counts={m:dict(modulus=m,pairs=0,outside_union=0,projection_failures={str(p):0 for p in PRIMES if m%p==0}) for m in moduli}
    total=0;intersections={k:0 for k in ['causal','full','tail']};rational={k:0 for k in intersections};examples=[]
    for i,(source,_,v,h,s,_) in enumerate(labels):
        nonself=allbits^(1<<i);c=crows[v]&nonself;f=(c|(packet[s]&lower[h]))&nonself;t=(c|packet[s])&nonself;rs=dict(causal=c,full=f,tail=t)
        for k,bits in rs.items():rational[k]+=bits.bit_count()
        memberships={}
        for m in moduli:
            factors=mod['moduli'][str(m)]['factors'];key=tuple(mod['prime_powers'][str(p)]['classes'][i] for p in factors)
            if key not in cache[m]:
                bits=allbits
                for p,k in zip(factors,key):bits &= components[p][k] if k>=0 else 0
                cache[m][key]=bits
            memberships[m]=cache[m][key]&nonself;counts[m]['pairs']+=memberships[m].bit_count()
        full=merge(memberships.values());reduced=merge(memberships[p] for p in PRIMES)
        assert full==reduced,'prime-basis union reduction failed'
        for m,bits in memberships.items():
            counts[m]['outside_union']+=(bits&~reduced).bit_count()
            for p in counts[m]['projection_failures']:counts[m]['projection_failures'][p]+=(bits&~memberships[int(p)]).bit_count()
        total+=reduced.bit_count()
        for k,bits in rs.items():intersections[k]+=(reduced&bits).bit_count()
        extras=reduced&~t
        if extras and len(examples)<8:
            j=(extras&-extras).bit_length()-1;p=next(p for p in PRIMES if memberships[p]&(1<<j))
            examples.append(dict(record_id='SUT01:union-example:A%06d:A%06d:%d'%(source,labels[j][0],p),source=source,target=labels[j][0],witness_modulus=p,outside='full and tail rational unions'))
    for m,row in counts.items():
        assert row['pairs']==mod['moduli'][str(m)]['pairs'];assert row['outside_union']==0 and not any(row['projection_failures'].values())
    if n==41013:assert rational==dict(causal=1359887866,full=1419567794,tail=1432502749)
    outside={k:total-v for k,v in intersections.items()};typed={k:rational[k]+outside[k] for k in rational}
    assert intersections['causal']<=intersections['full']<=intersections['tail']<=total<=n*(n-1)
    return dict(schema=1,record_id='SUT01:all-modular-union:v1',author='Komorebi P.',source_identity='CONDITIONAL',cohort=n,unit='ordered nonself model-label endpoint pairs',universe=n*(n-1),moduli=moduli,basis_primes=PRIMES,rational=rational,modular_union=total,intersections=intersections,outside=outside,typed_unions=typed,per_modulus=[counts[m] for m in moduli],examples=examples,union_semantics='At least one of the sixteen declared modular scopes; equivalently at least one of 2,3,5,7. No simultaneous modulus or exact integer operator is asserted. Rational unions retain full causal membership in both full and tail alternatives.')
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--inputs',required=True,type=Path);ap.add_argument('--output',required=True,type=Path);a=ap.parse_args();start=time.monotonic();out=calculate(*load(a.inputs));out['elapsed_seconds']=round(time.monotonic()-start,3);a.output.parent.mkdir(parents=True,exist_ok=True);a.output.write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({k:out[k] for k in ['modular_union','intersections','outside','typed_unions']}))
if __name__=='__main__':main()
