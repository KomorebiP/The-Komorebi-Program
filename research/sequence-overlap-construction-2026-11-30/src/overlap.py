"""SOV-01 exact source-oriented nonself endpoint accounting. No pair enumeration."""
import argparse, hashlib, json, time
from pathlib import Path

MODEL_SHA='6ddf5cced9392db4fcda6f550727dff113cb94fbd7d84fdc926dce00319fd7a8'
PINS={'lane-index.json':'2469c06edbd5bc8a88607cb27e42690a32a70421cff51fd35933a380a5c4b2c7','modular-membership-index.json':'698f95338382fef1c9f5682f9d3b2ba5f8478f8c66b083aca95051f79ce503d5'}
def load(folder):
    values=[]
    for name,digest in PINS.items():
        raw=(Path(folder)/name).read_bytes()
        if hashlib.sha256(raw).hexdigest()!=digest:raise ValueError('Changed predecessor: '+name)
        values.append(json.loads(raw))
    lane,mod=values
    assert lane['source_models_sha256']==MODEL_SHA
    assert [r[0] for r in lane['labels']]==mod['ids'] and len(mod['ids'])==41013
    return lane,mod
def groups(keys):
    out={}
    for i,k in enumerate(keys):out[k]=out.get(k,0)|(1<<i)
    return out
def union(values):
    out=0
    for v in values:out|=v
    return out
def calculate(lane,mod):
    labels=lane['labels'];n=len(labels);allbits=(1<<n)-1
    val=groups(r[2] for r in labels);height=groups(r[3] for r in labels);rad=groups(r[5] for r in labels)
    causal={v:val.get(None,0)|union(bits for w,bits in val.items() if v is not None and w is not None and w>=v) for v in val}
    lower={h:union(bits for k,bits in height.items() if k<=h) for h in height}
    packet=[union(rad.get(t,0) for t in edges) for edges in lane['radicalTargetsBySourceGroup']]
    components={}
    for p,info in mod['prime_powers'].items():
        classes=groups(info['classes'])
        components[int(p)]=[union(classes.get(t,0) for t in targets) for targets in info['targets']]
    counts={m:dict(modulus=int(m),modular=0,causal_intersection=0,full_intersection=0,tail_intersection=0,examples_outside_full=[],examples_outside_tail=[]) for m in mod['moduli']}
    totals=dict(causal=0,full=0,tail=0);caches={m:{} for m in counts}
    for i,(_,_,v,h,s,_) in enumerate(labels):
        nonself=allbits^(1<<i);c=causal[v]&nonself;t=(c|packet[s])&nonself;f=(c|(packet[s]&lower[h]))&nonself
        for key,bits in [('causal',c),('full',f),('tail',t)]:totals[key]+=bits.bit_count()
        for m,row in counts.items():
            factors=mod['moduli'][m]['factors'];key=tuple(mod['prime_powers'][str(p)]['classes'][i] for p in factors)
            cache=caches[m]
            if key not in cache:
                bits=allbits
                for p,k in zip(factors,key):bits &= components[p][k] if k>=0 else 0
                cache[key]=bits
            bits=cache[key]&nonself
            row['modular']+=bits.bit_count();row['causal_intersection']+=(bits&c).bit_count();row['full_intersection']+=(bits&f).bit_count();row['tail_intersection']+=(bits&t).bit_count()
            for scope,rational in [('full',f),('tail',t)]:
                extra=bits&~rational
                if extra and len(row['examples_outside_'+scope])<4:
                    j=(extra&-extra).bit_length()-1;row['examples_outside_'+scope].append([labels[i][0],labels[j][0]])
    for m,row in counts.items():
        old=mod['moduli'][m];assert row['modular']==old['pairs'] and row['causal_intersection']==old['overlap_with_rational_causal']
        for scope in ['causal','full','tail']:
            row['outside_'+scope]=row['modular']-row[scope+'_intersection']
            row[scope+'_typed_union']=totals[scope]+row['outside_'+scope]
        assert row['causal_intersection']<=row['full_intersection']<=row['tail_intersection']<=row['modular']
    if n==41013:assert totals==dict(causal=1359887866,full=1419567794,tail=1432502749)
    return dict(schema=1,record_id='SOV01:scope-overlaps:v1',author='Komorebi P.',unit='ordered nonself model-label endpoint pairs',cohort=n,source_identity='CONDITIONAL',rational=totals,moduli=sorted(counts.values(),key=lambda r:r['modulus']),union_semantics='endpoint predicates in alternative typed arithmetic scopes; no common exact operator asserted')
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--inputs',type=Path,required=True);ap.add_argument('--output',type=Path,required=True);a=ap.parse_args();start=time.monotonic();out=calculate(*load(a.inputs));out['elapsed_seconds']=round(time.monotonic()-start,3);a.output.parent.mkdir(parents=True,exist_ok=True);a.output.write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8');print(json.dumps(out['moduli'][-1]))
if __name__=='__main__':main()

