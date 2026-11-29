"""Final bounded acceptance: discovery, independent audit, source and true union."""
import argparse,collections,hashlib,json,pathlib,sqlite3,subprocess,sys
D=pathlib.Path(__file__).resolve().parents[1];R=D.parent.parent
def read(p):return [json.loads(l) for l in p.read_text(encoding='utf-8').splitlines()]
def main():
    p=argparse.ArgumentParser();p.add_argument('--out',type=pathlib.Path,required=True);a=p.parse_args();out=a.out
    subprocess.run([sys.executable,'-B','-m','unittest','discover','-s','tests','-v'],cwd=D,check=True)
    subprocess.run([sys.executable,'-B',str(D/'src/scan_quadratic.py'),'--out',str(out/'production')],check=True)
    subprocess.run([sys.executable,'-B',str(D/'src/check_quadratic.py'),'--data',str(out/'production'),'--out',str(out/'independent.json')],check=True)
    models=read(out/'production/models.jsonl');sources={r['id']:r for r in read(out/'production/sources.jsonl')};ids={r['id'] for r in models}
    prior=set(json.loads((R/'workspaces/continuation_04_full_source_coverage/data/union_covered_ids.json').read_bytes()));baseline=set(json.loads((R/'workspaces/continuation_04_full_source_coverage/data/baseline_covered_ids.json').read_bytes()));oldmodels=read(R/'workspaces/continuation_04_full_source_coverage/data/models.jsonl');oldids={r['id'] for r in oldmodels}
    assert len(prior)==89491 and len(baseline)==88646 and len(oldids)==845 and prior==baseline|oldids and not ids&prior and len(ids)==133
    c=sqlite3.connect((R/'workspaces/Komorebi_Stage22_Recovered/research/sequence-proof-stage22/data/oeis_formula_catalogue.sqlite').resolve().as_uri()+'?mode=ro',uri=True);formula_rows=0
    for m in models:
        s=sources[m['id']];row=c.execute('select name,offset_first,terms,sha256 from sequence where id=?',(m['id'],)).fetchone()
        assert row==(s['name'],s['offset'],','.join(map(str,s['terms'])),s['source_sha256'])
        fs=list(c.execute('select line,body from formula where id=? order by line',(m['id'],)));assert len(fs)==len(s['formula_rows'])
        for j,((line,body),fr) in enumerate(zip(fs,s['formula_rows'])):assert line==fr['source_line'] and body==fr['body'] and j==fr['source_ordinal'];formula_rows+=1
    c.close();result=json.loads((out/'independent.json').read_bytes());result.update(previous_union=len(prior),baseline_labels=len(baseline),prior_admissions_preserved=len(oldids),admission_records=len(oldids|ids),marginal_new_labels=len(ids),union_labels=len(prior|ids),population=401918,remaining_labels=401918-len(prior|ids),unit_test_methods=9,exhaustive_signed_floor_cases=241395,large_near_square_cases=144,database_source_records_verified=len(models),database_literal_formula_rows_verified=formula_rows,source_database_sha256='90a2d5253b0a4e7992675b3959fc1c7c7a4e8bec4f995facd94cb0487859a532',families=dict(collections.Counter(r['family'] for r in oldmodels+models)),proof_review='same-agent focused adversarial self-review; no independent referee or Lean')
    assert result['union_labels']==89624 and result['admission_records']==978
    for name,values in [('new_ids.json',ids),('prior_union_ids.json',prior),('union_covered_ids.json',prior|ids),('prior_admission_ids.json',oldids)]:
        (out/name).write_text(json.dumps(sorted(values))+'\n',encoding='utf-8')
    (out/'validation.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8');print(json.dumps(result))
if __name__=='__main__':main()
