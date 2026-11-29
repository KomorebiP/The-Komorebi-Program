"""Deterministic finite pilot; independently checked full-index certificates."""
import argparse,copy,json,time
from pathlib import Path
from construct import construct,read_models,CAPS
from check_operator import verify
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--models',type=Path,required=True);ap.add_argument('--selection',type=Path,required=True);ap.add_argument('--output',type=Path,required=True);a=ap.parse_args();start=time.monotonic();models=read_models(a.models);config=json.loads(a.selection.read_bytes());records=[];mutations=0
    for ispositive,key in [(True,'positive_candidates'),(False,'bounded_negative_controls')]:
        for source,target in config[key]:
            result=construct(models[source],models[target],config['max_shift'],config['max_degree'])
            row=dict(source=source,target=target,expected_membership_predicate=ispositive,result=result)
            if result['status']=='constructed':
                cert=result['certificate'];row['independent_check']=verify(cert,models)
                bad=copy.deepcopy(cert);bad['source']['offset']+=1
                try:verify(bad,models)
                except ValueError:mutations+=1
                else:raise AssertionError('offset mutation accepted')
                terms=next((t for terms in cert['operators'] for t in terms),None)
                if terms is not None:
                    bad=copy.deepcopy(cert);next(t for terms in bad['operators'] for t in terms)['coefficient']='999999999999999999'
                    try:verify(bad,models)
                    except ValueError:mutations+=1
                    else:raise AssertionError('coefficient mutation accepted')
            if not ispositive:assert result['status']=='unavailable'
            records.append(row);print(source,target,result['status'],flush=True)
    out=dict(record_id='SOV01:operator-pilot:v1',author='Komorebi P.',source_identity='CONDITIONAL',caps=CAPS,selection=config,records=records,constructed=sum(r['result']['status']=='constructed' for r in records),unavailable=sum(r['result']['status']=='unavailable' for r in records),rejected_mutations=mutations,elapsed_seconds=round(time.monotonic()-start,3))
    a.output.parent.mkdir(parents=True,exist_ok=True);a.output.write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({k:out[k] for k in ['constructed','unavailable','rejected_mutations']}))
if __name__=='__main__':main()
