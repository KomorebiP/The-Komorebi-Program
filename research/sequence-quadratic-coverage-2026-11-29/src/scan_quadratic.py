"""Source-bound producer scan; outputs are not accepted until audited."""
import argparse,collections,gzip,hashlib,json,pathlib,re,time
from quadratic import compile_model,evaluate,Reject,E
D=pathlib.Path(__file__).resolve().parents[1];R=D.parent.parent
from source_context import uncertain_contexts
def canonical(x):return json.dumps(x,sort_keys=True,separators=(',',':'),ensure_ascii=True)
def digest(x):return hashlib.sha256(canonical(x).encode()).hexdigest()
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--out',required=True,type=pathlib.Path);a=ap.parse_args();out=a.out;out.mkdir(parents=True,exist_ok=False);started=time.monotonic()
    for pin in json.loads((D/'INPUT_SHA256.json').read_bytes())['files']:assert hashlib.sha256((R/pin['path']).read_bytes()).hexdigest()==pin['sha256']
    covered=set(json.loads((R/'workspaces/continuation_04_full_source_coverage/data/union_covered_ids.json').read_bytes()));assert len(covered)==89491
    ledger={}
    with (R/'workspaces/Komorebi_OEIS_Coverage_Expansion/data/coverage_ledger.jsonl').open(encoding='utf-8') as f:
        for line in f:
            x=json.loads(line)
            if x['id'] not in covered:ledger[x['id']]=(x['source_sha256'],x.get('gap_class'))
    assert len(ledger)==312427
    skipped={'explicit_quarantine','finite_full_dead','negative_or_missing_offset','fewer_than_five_archived_terms','metadata_model_no_terms'}
    accepted=[];sources=[];rejections=[];counts=collections.Counter();seen=set();context_exclusions=[]
    with gzip.open(R/'workspaces/continuation_03_source_recovery/results/recovery_v2/source_rows.jsonl.gz','rt',encoding='utf-8') as f:
        for line in f:
            row=json.loads(line);rid=row['id']
            if rid in covered or rid not in ledger:continue
            assert row['source_sha256']==ledger[rid][0]
            if ledger[rid][1] in skipped or row['offset'] is None or row['offset']<0 or len(row['terms'])<5:continue
            contexts=uncertain_contexts(row['formula_rows'])
            for clause in row['formula_rows']:
                body=clause['body']
                if not re.match(r'\s*a\(n\)\s*=',body,re.I) or not re.search(r'\bsqrt\s*\(',body,re.I) or not re.search(r'\b(floor|ceil|ceiling)\s*\(',body,re.I):continue
                counts['attempts']+=1
                if contexts.get(clause['source_ordinal']):context_exclusions.append(dict(id=rid,source_clause=clause,context=contexts[clause['source_ordinal']]));continue
                try:
                    model=compile_model(body,row['offset']);got=[evaluate(model['ast'],n) for n in range(row['offset'],row['offset']+len(row['terms']))]
                    if any(v.denominator!=1 for v in got) or list(map(int,got))!=row['terms']:raise Reject('source term mismatch')
                except (Reject,ArithmeticError,ValueError,TypeError,RecursionError) as e:
                    counts[str(e)]+=1;rejections.append(dict(id=rid,source_sha256=row['source_sha256'],source_clause=clause,reason=str(e)));continue
                rec=dict(record_id='KCE-03:MODEL:'+digest([rid,row['source_sha256'],model])[:24],id=rid,oeis_id='A%06d'%rid,family='guarded_quadratic_floor',kind='quadratic_expression',source_sha256=row['source_sha256'],source_clause={'field':'F',**clause},source_origin=row['origin'],evidence_status='CONDITIONAL',mathematical_model_status='EXACT under recorded guards',parent_ids=[],checked_terms=len(got),**model)
                assert rid not in seen;seen.add(rid);accepted.append(rec);sources.append(row);counts['producer_candidates']+=1;break
    for name,rows in [('models.jsonl',accepted),('sources.jsonl',sources),('rejections.jsonl',rejections),('source_context_exclusions.jsonl',context_exclusions)]:
        (out/name).write_text(''.join(canonical(r)+'\n' for r in rows),encoding='utf-8')
    summary=dict(status='producer candidates; independent audit pending',candidate_models=len(accepted),checked_term_positions=sum(r['checked_terms'] for r in accepted),reasons=dict(counts),context_exclusions=len(context_exclusions),elapsed_seconds=time.monotonic()-started)
    (out/'summary.json').write_text(json.dumps(summary,indent=2)+'\n',encoding='utf-8');print(json.dumps(summary))
if __name__=='__main__':main()
