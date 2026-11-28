"""Exact counting invariants, not a new proof of the archived census algorithms."""
import argparse,collections,gzip,hashlib,json,pathlib
D=pathlib.Path(__file__).resolve().parents[1]
def read(name):return json.loads((D/'inputs'/name).read_bytes())
def causal_count(histogram):
    # Infinity is the valuation of the zero series. Remove all N self-pairs.
    return sum(a*b for x,a in histogram.items() for y,b in histogram.items() if y is None or x is not None and y>=x)-sum(histogram.values())
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--out',type=pathlib.Path);args=parser.parse_args();out=args.out or D/'data';out.mkdir(parents=True,exist_ok=True)
    pins=read_pins=json.loads((D/'INPUT_SHA256.json').read_bytes())['files']
    for row in pins:assert hashlib.sha256((D/row['path']).read_bytes()).hexdigest()==row['sha256']
    with gzip.open(D/'inputs/rational-models.jsonl.gz','rt',encoding='utf-8') as f:models=[json.loads(s) for s in f]
    ids=[r['id'] for r in models];assert len(ids)==len(set(ids))==41013
    hist=collections.Counter();lookup=[]
    for r in models:
        assert r['q'][0]!=0
        v=next((i for i,c in enumerate(r['p']) if c),None);hist[v]+=1
        lookup.append([r['id'],r['offset'],v])
    canonical=read('rational-canonical.json')['canonical'];lanes=read('rational-lanes4.json');modular=read('congruence-v2-census.json');stable=read('congruence-v3-stable.json');coverage=read('coverage-status.json');round2=read('round2-status.json')
    assert len({r['canonical_object_id'] for r in models})==canonical['canonical_aligned_local_gfs']==40989
    assert len({(r['offset'],r['canonical_object_id']) for r in models})==canonical['canonical_offset_and_local_gfs']==41008
    causal=causal_count(hist);assert causal==canonical['causal_rational_label_pairs']==1359887866
    for scope in ('full','tail'):assert lanes['causal_union']['polynomial_'+scope]==causal+lanes['noncausal_extra']['polynomial_'+scope]
    assert (lanes['causal_union']['polynomial_full'],lanes['causal_union']['polynomial_tail'])==(1419567794,1432502749)
    rows=[]
    for category in ('prime_powers','composites'):
        for modulus,r in modular[category].items():
            assert r['causal_pairs']==r['intersection_integer_causal']+r['modular_only']
            assert 0<=r['causal_pairs']<=r['eligible']*(r['eligible']-1)
            rows.append(dict(modulus=int(modulus),kind=category,eligible=r['eligible'],pairs=r['causal_pairs'],overlap_with_rational_causal=r['intersection_integer_causal'],outside_rational_causal=r['modular_only']))
    assert stable['exact'] and stable['deferred_residual_comparisons']==0 and stable['ordered_nonself_stable_lower_bound']==stable['ordered_nonself_stable_upper_bound']==853585213
    assert coverage['union_labels']==89491
    data=dict(schema=1,author='Komorebi P.',cohort_labels=41013,canonical_rational_functions=40989,offset_aware_objects=41008,causal_rational_pairs=causal,full_transfer_union=1419567794,tail_transfer_union=1432502749,stable_integral_quotient_pairs=853585213,stable_eligible_labels=41012,coverage_labels=89491,coverage_population=401918,modular=sorted(rows,key=lambda x:x['modulus']),record_inventory=round2['round2_indexed_by_type'],indexed_locations=round2['round2_indexed_row_locations'],distinct_serialized_payloads=round2['round2_unique_serialized_record_payloads'],source_identity='CONDITIONAL',new_formula_total_established=False,scope='Ordered nonself label endpoint pairs on fixed aligned local models. Full and tail are alternative domains; moduli and grammars overlap. Counts are not unique formula records or operator maps.',verification_this_release='Recomputed model distinctness, valuations and causal count; checked archived union arithmetic and modular intersection identities. Polynomial-lane and modular ideal incidence were not rerun.',original_provenance_limitations='Two Round II revision-parent mismatches retained in round2-status.json; no invented direct lineage; no new Lean verification.')
    assert next(r for r in rows if r['modulus']==900)['pairs']==984131333
    (out/'inventory.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf-8')
    (out/'cohort.json').write_text(json.dumps(lookup,separators=(',',':'))+'\n',encoding='utf-8')
    result=dict(status='PASS',assertion_tested='Pinned inputs, exact cohort and canonical-object cardinalities, independent causal count, union arithmetic and per-modulus overlap arithmetic.',models=len(models),modular_receipts=len(rows),causal_pairs=causal,full_union=1419567794,tail_union=1432502749,scope_limit=data['verification_this_release'])
    (out/'audit.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8');print(json.dumps(result))
if __name__=='__main__':main()
