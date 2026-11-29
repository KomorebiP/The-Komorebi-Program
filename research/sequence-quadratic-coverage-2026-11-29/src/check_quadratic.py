"""Independent finite arithmetic plus source/certificate replay and controls."""
import argparse,collections,copy,hashlib,json,pathlib,time
from independent import value,normalized_value,floor_witness
D=pathlib.Path(__file__).resolve().parents[1]
def canonical(x):return json.dumps(x,sort_keys=True,separators=(',',':'),ensure_ascii=True)
def digest(x):return hashlib.sha256(canonical(x).encode()).hexdigest()
def binding(model,source):
    from source_context import uncertain_contexts
    assert model['id']==source['id'] and model['offset']==source['offset'] and model['source_sha256']==source['source_sha256']
    clause=model['source_clause'];original=next(c for c in source['formula_rows'] if c['source_ordinal']==clause['source_ordinal'])
    assert clause=={'field':'F',**original}
    assert not uncertain_contexts(source['formula_rows']).get(clause['source_ordinal'])
def replay(model,source):
    from quadratic import compile_model
    binding(model,source);expected=compile_model(model['source_clause']['body'],model['offset'])
    assert all(model[k]==v for k,v in expected.items())
    assert model['record_id']=='KCE-03:MODEL:'+digest([model['id'],model['source_sha256'],expected])[:24]
def audit(data):
    models=[json.loads(l) for l in (data/'models.jsonl').read_text(encoding='utf-8').splitlines()];sources={r['id']:r for r in map(json.loads,(data/'sources.jsonl').read_text(encoding='utf-8').splitlines())};assert len(models)==len(sources)==len({r['id'] for r in models})
    stats=collections.Counter();began=time.monotonic();obligations=0
    for i,m in enumerate(models):
        source=sources[m['id']];replay(m,source);obligations+=len(m['guards'])
        # Binding and structural controls are checked before any record digest.
        for field in ('offset','source_clause','ast','guards'):
            bad=copy.deepcopy(m)
            if field=='offset':bad[field]+=1
            elif field=='source_clause':bad[field]['body']+=' + 1'
            elif field=='ast':bad[field]=['add',bad[field],['const',1,1]]
            else:bad[field]=[]
            try:replay(bad,source)
            except (AssertionError,ValueError,StopIteration):stats[field+'_mutations_rejected']+=1
            else:raise AssertionError('mutation accepted: '+field)
        for j,expected in enumerate(source['terms']):
            n=source['offset']+j;got=value(m['source_ast'],n,stats);normal=normalized_value(m['ast'],n,stats)
            assert got.denominator==1 and int(got)==expected and got==normal,(m['oeis_id'],n,str(got),expected,str(normal))
            stats['independent_source_positions']+=1
        contextual=copy.deepcopy(source);contextual['formula_rows'].insert(0,dict(body='Conjecture: (Start)',source_ordinal=-1))
        try:binding(m,contextual)
        except AssertionError:stats['source_context_mutations_rejected']+=1
        else:raise AssertionError('uncertain source context accepted')
        assert value(m['source_ast'],source['offset'])!=source['terms'][0]+1;stats['term_mutations_rejected']+=1
        if i%20==0:print('checked',i+1,'of',len(models),'models',flush=True)
    report=dict(outcome='implementation and finite assertion verified in stated range',checkpoint='KCE-03',models=len(models),source_identity='CONDITIONAL',new_labels=len(models),domain_guard_obligations=obligations,arithmetic='Independent Fraction source-tree intervals; exact rational simplification fallback; independent signed-square floor inequalities.',parser_audit='Source-to-AST and guard replay reuse the producer parser/compiler. Independent parser verification is not claimed.',elapsed_seconds=time.monotonic()-began,**dict(stats))
    return report
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--data',required=True,type=pathlib.Path);ap.add_argument('--out',required=True,type=pathlib.Path);a=ap.parse_args();result=audit(a.data);a.out.parent.mkdir(parents=True,exist_ok=True);a.out.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8');print(json.dumps(result))
if __name__=='__main__':main()
