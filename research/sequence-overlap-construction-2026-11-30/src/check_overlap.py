"""Independent target-oriented weighted incidence recount; no producer import."""
import argparse,hashlib,json,time
from pathlib import Path
def mask_groups(seq):
    out={}
    for i,key in enumerate(seq):out[key]=out.get(key,0)+(1<<i)
    return out
def combine(items):
    ans=0
    for item in items:ans|=item
    return ans
def check(folder,result):
    expected={'lane-index.json':'2469c06edbd5bc8a88607cb27e42690a32a70421cff51fd35933a380a5c4b2c7','modular-membership-index.json':'698f95338382fef1c9f5682f9d3b2ba5f8478f8c66b083aca95051f79ce503d5'}
    raw=[(Path(folder)/p).read_bytes() for p in expected]
    assert all(hashlib.sha256(b).hexdigest()==v for b,v in zip(raw,expected.values()))
    lane,mod=map(json.loads,raw);labels=lane['labels'];n=len(labels);assert n==41013 and [r[0] for r in labels]==mod['ids']
    allmask=(1<<n)-1;vals=mask_groups(r[2] for r in labels);heights=mask_groups(r[3] for r in labels);sg=mask_groups(r[4] for r in labels)
    # Transpose the radical relation before forming any endpoint bitset.
    incoming=[[] for _ in range(lane['counts']['target_radical_groups'])]
    for s,targets in enumerate(lane['radicalTargetsBySourceGroup']):
        for t in targets:incoming[t].append(s)
    pol=[combine(sg.get(s,0) for s in sources) for sources in incoming]
    crows={v:allmask if v is None else combine(bits for w,bits in vals.items() if w is not None and w<=v) for v in vals}
    grows={h:combine(bits for k,bits in heights.items() if k>=h) for h in heights}
    inverse={}
    for p,info in mod['prime_powers'].items():
        cls=mask_groups(info['classes']);table=[0]*len(info['targets'])
        for s,ts in enumerate(info['targets']):
            for t in ts:table[t]|=cls.get(s,0)
        inverse[int(p)]=table
    totals=[0,0,0];acc={m:[0,0,0,0] for m in mod['moduli']};cache={m:{} for m in acc}
    # Identical target signatures are counted with their multiplicities. Each
    # target's own diagonal is then subtracted only if its incidence holds.
    signatures={}
    ps=sorted(inverse)
    for j,r in enumerate(labels):
        key=(r[2],r[3],r[5],tuple(mod['prime_powers'][str(p)]['classes'][j] for p in ps))
        if key not in signatures:signatures[key]=[0,0]
        signatures[key][0]+=1;signatures[key][1]|=1<<j
    for (v,h,rad,classes),(weight,diagonal) in signatures.items():
        c=crows[v];f=c|(pol[rad]&grows[h]);t=c|pol[rad];rs=[c,f,t]
        for k,bits in enumerate(rs):totals[k]+=weight*bits.bit_count()-(bits&diagonal).bit_count()
        pcs=dict(zip(ps,classes))
        for m,info in mod['moduli'].items():
            key=tuple(pcs[p] for p in info['factors'])
            if key not in cache[m]:
                bits=allmask
                for p,k in zip(info['factors'],key):bits &= inverse[p][k] if k>=0 else 0
                cache[m][key]=bits
            bits=cache[m][key];acc[m][0]+=weight*bits.bit_count()-(bits&diagonal).bit_count()
            for k,r in enumerate(rs,1):b=bits&r;acc[m][k]+=weight*b.bit_count()-(b&diagonal).bit_count()
    assert totals==[result['rational'][k] for k in ['causal','full','tail']]
    for r in result['moduli']:
        assert acc[str(r['modulus'])]==[r[k] for k in ['modular','causal_intersection','full_intersection','tail_intersection']]
        for k,z in zip(['causal','full','tail'],totals):assert r['outside_'+k]==r['modular']-r[k+'_intersection'] and r[k+'_typed_union']==z+r['outside_'+k]
        byid={r[0]:i for i,r in enumerate(labels)}
        for scope in ['full','tail']:
            for a,b in r['examples_outside_'+scope]:
                i,j=byid[a],byid[b];assert i!=j
                for p in mod['moduli'][str(r['modulus'])]['factors']:
                    q=mod['prime_powers'][str(p)];sc,tc=q['classes'][i],q['classes'][j]
                    assert sc>=0 and tc>=0 and tc in q['targets'][sc]
                source,target=labels[i],labels[j]
                causal=target[2] is None or source[2] is not None and target[2]>=source[2]
                packet=target[5] in lane['radicalTargetsBySourceGroup'][source[4]] and (scope=='tail' or source[3]>=target[3])
                assert not(causal or packet)
    return dict(record_id='SOV01:independent-overlap-check:v1',status='PASS',cohort=n,target_signature_groups=len(signatures),moduli=len(acc),method='transposed class incidences; weighted target signatures; explicit diagonal subtraction',source_identity='CONDITIONAL')
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--inputs',type=Path,required=True);ap.add_argument('--result',type=Path,required=True);ap.add_argument('--output',type=Path,required=True);a=ap.parse_args();start=time.monotonic();out=check(a.inputs,json.loads(a.result.read_bytes()));out['elapsed_seconds']=round(time.monotonic()-start,3);a.output.write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out))
if __name__=='__main__':main()
