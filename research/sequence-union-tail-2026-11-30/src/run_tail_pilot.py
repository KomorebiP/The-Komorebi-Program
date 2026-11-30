"""Execute the declared SUT-01 selection; caller supplies the bounded-run manifest.

The selection contract must exist before this command is run. Never overwrite an
existing result. A failed bounded search is unavailable, not nonmembership.
"""
import argparse,hashlib,json,platform,time
from pathlib import Path
import construct_tail as producer
import check_tail as checker

INDEX_SHA='2469c06edbd5bc8a88607cb27e42690a32a70421cff51fd35933a380a5c4b2c7'
def predicates(index,source,target):
    labels={r[0]:r for r in index['labels']};a,b=labels[source],labels[target]
    causal=b[2] is None or a[2] is not None and b[2]>=a[2]
    spectral=b[5] in index['radicalTargetsBySourceGroup'][a[4]]
    full=spectral and a[3]>=b[3]
    return dict(causal_full=causal,polynomial_full=full,polynomial_tail=spectral,union_full=causal or full,union_tail=causal or spectral)
def run(models_path,index_path,pairs_path):
    raw=index_path.read_bytes()
    if hashlib.sha256(raw).hexdigest()!=INDEX_SHA:raise ValueError('frozen lane index hash')
    index=json.loads(raw);models=producer.read_models(models_path);bound=checker.read_models(models_path)
    selection=json.loads(pairs_path.read_bytes())
    if selection['schema']!='SUT01-tail-pilot-contract-v1':raise ValueError('pilot contract schema')
    settings=selection['basis'];out=[];started=time.monotonic()
    for kind in ['positive_candidates','bounded_negative_controls']:
        for row in selection[kind]:
            sid,tid=row['source'],row['target']
            if sid==tid or predicates(index,sid,tid)!=row['expected']:raise ValueError('selection predicate mismatch')
            if kind=='positive_candidates' and (row['expected']['union_full'] or not row['expected']['polynomial_tail']):raise ValueError('positive is not full-union-negative/tail-positive')
            attempt=producer.construct(models[sid],models[tid],settings['max_shift'],settings['max_degree'],settings['residual_degree'])
            item=dict(selection_record_id=row['record_id'],source=sid,target=tid,selection_kind=kind,expected=row['expected'],construction=attempt)
            if attempt['status']=='constructed':
                try:
                    item['check']=checker.verify(attempt['certificate'],bound)
                    if not item['check']['archived_bindings']:raise ValueError('pilot archive binding mandatory')
                    if kind=='positive_candidates' and item['check']['lane_cutoff']==0:raise ValueError('selected tail-only pair unexpectedly has a full source-only identity')
                except ValueError as ex:
                    item['check']=dict(status='FAIL',reason=str(ex),outcome='resource inconclusive' if 'cap' in str(ex) else 'certificate or selection failure')
            out.append(item)
    good=sum(i.get('check',{}).get('status')=='PASS' for i in out if i['selection_kind']=='positive_candidates')
    controls=sum(i['construction']['status']=='unavailable' for i in out if i['selection_kind']=='bounded_negative_controls')
    passed=good==len(selection['positive_candidates']) and controls==len(selection['bounded_negative_controls'])
    return dict(schema='SUT01-tail-pilot-result-v1',record_id='SUT01:tail-pilot:v1',author='Komorebi P.',status='PASS' if passed else 'INCOMPLETE',
                assertion_tested='Every declared positive yields a Fraction-checked residual identity and raw boundary certificate; declared controls return bounded unavailable.',
                models_sha256=producer.MODEL_SHA,index_sha256=INDEX_SHA,pairs_sha256=hashlib.sha256(pairs_path.read_bytes()).hexdigest(),
                software=dict(python=platform.python_version(),sympy=producer.s.__version__),basis=settings,
                positive_label_pairs=len(selection['positive_candidates']),positive_certificates_checked=good,
                negative_control_label_pairs=len(selection['bounded_negative_controls']),bounded_unavailable_controls=controls,
                seconds=time.monotonic()-started,attempts=out,
                nonclaims='Selected label pairs, certificate records and ordered operator expressions are separate units. No exhaustive census, novelty, optimality, source-only full construction or universal solution-space transfer is asserted.')
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--models',type=Path,required=True);ap.add_argument('--lane-index',type=Path,required=True);ap.add_argument('--pairs',type=Path,required=True);ap.add_argument('--output',type=Path,required=True);a=ap.parse_args()
    producer.guard_output(a.output)
    if a.output.exists():raise ValueError('preserve existing pilot result; choose a new output path')
    result=run(a.models,a.lane_index,a.pairs);a.output.parent.mkdir(parents=True,exist_ok=True)
    with a.output.open('x',encoding='utf-8') as f:f.write(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:result[k] for k in ['status','positive_label_pairs','positive_certificates_checked','negative_control_label_pairs','bounded_unavailable_controls','seconds']}))
    if result['status']!='PASS':raise SystemExit(1)
if __name__=='__main__':main()
