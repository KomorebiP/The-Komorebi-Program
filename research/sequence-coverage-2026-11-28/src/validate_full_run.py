"""Full-source scan, preservation of accepted prior bindings, and independent audit."""
import sys,pathlib,subprocess,json,argparse,sqlite3
from independent_math import Engine

def read(p):return [json.loads(s) for s in p.read_text(encoding='utf-8').splitlines()]
def dump(p,rows):p.write_text(''.join(json.dumps(r,sort_keys=True,separators=(',',':'))+'\n' for r in rows),encoding='utf-8')

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--base',required=True);ap.add_argument('--out',required=True);ap.add_argument('--source-rows',required=True);ap.add_argument('--database',required=True);ap.add_argument('--prior-data',required=True);a=ap.parse_args()
    D=pathlib.Path(__file__).resolve().parents[1];out=pathlib.Path(a.out).resolve();base=pathlib.Path(a.base).resolve();prior=pathlib.Path(a.prior_data).resolve()
    subprocess.run([sys.executable,'-B','-m','unittest','discover','-s','tests','-v'],cwd=D,check=True)
    parent=json.loads((D/'inputs/recovered_parent_models.json').read_text(encoding='utf-8'));engine=Engine({r['id']:r for r in parent});positions=0
    c=sqlite3.connect(pathlib.Path(a.database).resolve().as_uri()+'?mode=ro',uri=True)
    for r in parent:
        x=c.execute('select name,offset_first,terms,sha256 from sequence where id=?',(r['id'],)).fetchone()
        assert x==(r['source_name'],r['offset'],','.join(map(str,r['source_terms'])),r['source_sha256'])
        got=[engine.value(r['id'],r['offset']+j) for j in range(len(r['source_terms']))];assert got==r['source_terms'];positions+=len(got)
    c.close()
    subprocess.run([sys.executable,'-B','-u','src/scan.py','--base',str(base),'--source-rows',str(pathlib.Path(a.source_rows).resolve()),'--recovered-parents','--output',str(out/'production')],cwd=D,check=True)
    P=out/'production';accepted=out/'accepted';accepted.mkdir()
    current={r['id']:r for r in read(P/'models.jsonl')};previous={r['id']:r for r in read(prior/'models.jsonl')};assert set(previous)<=set(current)
    marginal=sorted(set(current)-set(previous));current.update(previous)
    sources={r['id']:r for r in read(P/'sources.jsonl')};sources.update({r['id']:r for r in read(prior/'sources.jsonl')})
    parents={r['id']:r for r in read(P/'parents.jsonl')}
    for r in read(prior/'parents.jsonl'):
        if r['id'] in parents:assert r==parents[r['id']],('parent binding changed',r['id'])
        parents[r['id']]=r
    dump(accepted/'models.jsonl',[current[i] for i in sorted(current)]);dump(accepted/'sources.jsonl',[sources[i] for i in sorted(current)]);dump(accepted/'parents.jsonl',[parents[i] for i in sorted(parents)])
    for n in ['baseline_covered_ids.json','new_ids.json']:(accepted/n).write_bytes((P/n).read_bytes())
    (accepted/'marginal_ids.json').write_text(json.dumps(marginal)+'\n',encoding='utf-8');(accepted/'prior_admission_ids.json').write_text(json.dumps(sorted(previous))+'\n',encoding='utf-8')
    subprocess.run([sys.executable,'-B','-u','src/check_delta.py','--data',str(accepted),'--result',str(out/'independent.json')],cwd=D,check=True)
    result=json.loads((out/'independent.json').read_text(encoding='utf-8'));result.update({'previous_union':88774,'prior_admissions_preserved':len(previous),'marginal_new_labels':len(marginal),'reconstructed_parent_definitions':len(parent),'independent_reconstructed_parent_positions':positions,'unit_test_methods':12,'source_context_exclusion_records':sum(1 for _ in (P/'source_context_exclusions.jsonl').open(encoding='utf-8'))})
    baseline=json.loads((accepted/'baseline_covered_ids.json').read_text());union=sorted(set(baseline)|set(current));assert len(union)==result['union_labels'] and len(union)==88774+len(marginal)
    (accepted/'union_covered_ids.json').write_text(json.dumps(union)+'\n',encoding='utf-8');(accepted/'summary.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8');(out/'validation.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(result),flush=True)

if __name__=='__main__':main()
