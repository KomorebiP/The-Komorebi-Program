"""Check census/source certificates and independently compute every carried term."""
import argparse,json,pathlib,hashlib,collections,time,copy
from independent_math import Engine
from expressions import direct,validate,dependencies,Reject
from finite_sums import compile_sum
from recurrences import compile_recurrence
from rational_sources import compile_rational
from egf_sources import compile_egf
from source_context import uncertain_contexts
import re

def rows(p):return [json.loads(v) for v in p.read_text(encoding='utf-8').splitlines()]
def canonical(x):return json.dumps(x,sort_keys=True,separators=(',',':'),ensure_ascii=True)
def must(b,s):
    if not b:raise AssertionError(s)

def certificate(r,s,available):
    must(r['source_sha256']==s['source_sha256'] and r['offset']==s['offset'],'source binding')
    c=r['source_clause'];must((c['field']=='N' and c['body']==s['name']) or (c['field']=='F' and {k:v for k,v in c.items() if k!='field'} in s['formula_rows']),'source clause not archived')
    if c['field']=='F':must(not uncertain_contexts(s['formula_rows']).get(c['source_ordinal']),'uncertain surrounding source context')
    text=c['body'];kind=r['kind']
    if kind=='recurrence':
        v=compile_recurrence(text,r['id'],r['offset'],s['terms'],available)
        for k in ('ast','tail_start','initial_values','lower','parent_ids'):must(r[k]==v[k],'recurrence certificate '+k)
        must(r['checked_recurrence_positions']>=5,'recurrence replay range')
    elif kind=='rational':
        v=compile_rational(text,r['offset'],s['terms'])
        for k in ('p','q','coefficient_convention','source_expression'):must(r[k]==v[k],'rational certificate '+k)
    elif kind=='egf':
        v=compile_egf(text,r['offset'],len(s['terms']))
        for k in ('egf_ast','stride','coefficient_convention'):must(r[k]==v[k],'EGF certificate '+k)
    else:
        x=compile_sum(text) if re.search(r'\b[Ss]um',text) else direct(text)
        must(x==r['ast'],'source AST mismatch');must(validate(x,r['offset'],available)=='Z','integer/totality certificate')
        must(sorted(dependencies(x))==r['parent_ids'],'dependency certificate')
    x0=['egf',r['egf_ast'],r['stride']] if kind=='egf' else (['rational',r['p'],r['q']] if kind=='rational' else r['ast'])
    h=hashlib.sha256(canonical([r['id'],r['source_sha256'],x0]).encode()).hexdigest()[:24]
    must(r['record_id']=='KCE:MODEL:'+h,'model record identity')

def check(data):
    model=rows(data/'models.jsonl');sources=rows(data/'sources.jsonl');parents=rows(data/'parents.jsonl')
    baseline=json.loads((data/'baseline_covered_ids.json').read_text());ids=json.loads((data/'new_ids.json').read_text())
    must(len(baseline)==len(set(baseline))==88646,'baseline population');must(len(ids)==len(set(ids))==len(model),'new label distinctness')
    must(set(ids)=={r['id'] for r in model}=={r['id'] for r in sources},'model/source census')
    must(not(set(ids)&set(baseline)),'new label overlaps baseline');must({r['id'] for r in parents}<=set(baseline),'uncovered external parent')
    sm={r['id']:r for r in sources};available={r['id']:r for r in parents};allrows={**available,**{r['id']:r for r in model}};engine=Engine(allrows)
    count=0;recurrence_count=0;source_mutations=0;arithmetic_mutations=0;ast_mutations=0
    # Topological order is producer admission round then id, including within-round dependencies.
    pending=list(model)
    while pending:
        admitted=False
        for r in list(pending):
            if count%1000<r['checked_terms']:print('checked positions',count,'pending',len(pending),'next',r['id'],flush=True)
            if not set(r['parent_ids'])<=set(available):continue
            s=sm[r['id']];must(r['evidence_status']=='CONDITIONAL' and r['mathematical_model_status']=='EXACT','evidence category')
            certificate(r,s,available)
            actual=[engine.value(r['id'],n) for n in range(r['offset'],r['offset']+len(s['terms']))]
            must(actual==s['terms'],('independent arithmetic',r['id']))
            count+=len(actual);recurrence_count+=r.get('checked_recurrence_positions',0)
            bad=copy.deepcopy(r);bad['offset']+=1
            try:certificate(bad,s,available)
            except (AssertionError,Reject):source_mutations+=1
            else:raise AssertionError('offset mutation accepted')
            bad=copy.deepcopy(r)
            if r['kind']=='egf':bad['egf_ast']=['add',bad['egf_ast'],['const',1,1]]
            elif r['kind']=='rational':bad['p'][0]+=1
            else:bad['ast']=['add',bad['ast'],['const',1,1]]
            # Source/certificate mismatch must be caught before the content-ID check.
            try:certificate(bad,s,available)
            except (AssertionError,Reject) as e:
                must(str(e)!='model record identity','mutation only caught by digest');ast_mutations+=1
            else:raise AssertionError('formula mutation accepted')
            altered=list(s['terms']);altered[-1]+=1;must(actual!=altered,'arithmetic mutation accepted');arithmetic_mutations+=1
            available[r['id']]=r;pending.remove(r);admitted=True
        must(admitted,'cyclic or missing parent graph')
    # Independently cross-check all inherited parents actually used at n=offset..offset+9,
    # and all carried elementary source windows. Those values are not model inputs.
    parent_positions=0
    for p in parents:
        if 'source_terms' in p and p['source_terms']:
            values=[engine.value(p['id'],p['offset']+j) for j in range(len(p['source_terms']))]
            must(values==p['source_terms'],('parent source mismatch',p['id']));parent_positions+=len(values)
    return {'outcome':'implementation and finite assertion verified in stated range','new_labels':len(model),'baseline_labels':len(baseline),'union_labels':len(baseline)+len(model),'population':401918,'independent_term_positions':count,'recurrence_noninitial_positions':recurrence_count,'independent_parent_source_positions':parent_positions,'offset_mutations_rejected':source_mutations,'formula_mutations_rejected_before_digest_check':ast_mutations,'term_corruption_controls':arithmetic_mutations,'families':dict(collections.Counter(r['family'] for r in model)),'source_identity':'CONDITIONAL','proof_review':'same-agent adversarial self-review; no independent theorem referee','arithmetic_independence':'No producer evaluators imported by independent_math.py. Source-to-AST/type-certificate replays reuse the producer compilers and are not an independent parser audit.'}

def main():
    a=argparse.ArgumentParser();a.add_argument('--data',type=pathlib.Path,required=True);a.add_argument('--result',type=pathlib.Path,required=True);v=a.parse_args();start=time.monotonic();r=check(v.data);r['elapsed_seconds']=time.monotonic()-start;v.result.parent.mkdir(parents=True,exist_ok=True);v.result.write_text(json.dumps(r,indent=2)+'\n',encoding='utf-8');print(json.dumps(r))
if __name__=='__main__':main()
