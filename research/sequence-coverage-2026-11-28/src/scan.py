"""Compile source declarations against an immutable recovered population."""
import argparse,collections,gzip,hashlib,importlib.util,json,pathlib,sys,time,sqlite3
from fractions import Fraction as F
from expressions import *
import seeds
from recurrences import compile_recurrence
from rational_sources import compile_rational
from finite_sums import compile_sum
from egf_sources import compile_egf,coefficients as egf_coefficients
from source_context import uncertain_contexts
D=pathlib.Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('legacy',D/'inputs/legacy_coverage.py');legacy=importlib.util.module_from_spec(spec);spec.loader.exec_module(legacy)
def module(name,path):
    s=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m
named=module('inherited_named',D/'inputs/vi/anchors/anchor_models6.py')
arithmetic=module('inherited_arithmetic',D/'inputs/vi/support_v5/arithmetic/seeds5.py')
def read(p):
    op=gzip.open if str(p).endswith('.gz') else open
    with op(p,'rt',encoding='utf-8') as f:
        for l in f:yield json.loads(l)
def canonical(x):return json.dumps(x,sort_keys=True,separators=(',',':'),ensure_ascii=True)
def digest(x):return hashlib.sha256(canonical(x).encode()).hexdigest()

class Models:
    def __init__(self):self.rows={};self.cache={};self.used=set()
    def value(self,i,n):
        r=self.rows[i];o=r['offset'];k=n-o;need(0<=k<=4096,'parent index cap')
        key=(i,n)
        if key in self.cache:return self.cache[key]
        self.used.add(i)
        if r['kind']=='rational':
            values=r.setdefault('_values',[])
            if '_pq' not in r:
                p=list(map(F,r['p']));q=list(map(F,r['q']));need(q[0]==1,'parent rational normalization');r['_pq']=(p,[(j,v) for j,v in enumerate(q) if j and v])
            p,q=r['_pq']
            while len(values)<=k:
                j=len(values);v=(p[j] if j<len(p) else 0)-sum(c*values[j-t] for t,c in q if t<=j)
                need(v.denominator==1 and abs(v.numerator).bit_length()<=200000,'parent rational arithmetic cap');values.append(v)
            v=values[k]
        elif r['kind']=='legacy':
            vals=r.setdefault('_values',[])
            if len(vals)<=k:vals[:]=legacy.value_list(r['model'],k+1)
            v=F(vals[k])
        elif r['kind']=='seed':v=seeds.value(r['op'],n)
        elif r['kind']=='egf':
            cs=egf_coefficients(r['egf_ast'],r['stride']*n+1);v=cs[r['stride']*n]
        elif r['kind']=='inherited_named':v=named.value(r['model'],n)
        elif r['kind']=='inherited_arithmetic':v=arithmetic.value(r['model']['op'],n)
        elif r['kind']=='recurrence':
            vals=r.setdefault('_values',list(r['initial_values']))
            while len(vals)<=k:
                j=o+len(vals);v=evaluate(r['ast'],j,self.value);need(v.denominator==1,'recurrence integer output');vals.append(int(v))
            v=vals[k]
        else:v=evaluate(r['ast'],n,self.value)
        need(F(v).denominator==1,'parent noninteger');self.cache[key]=int(v);return int(v)
    def export(self,needed):
        found=set();stack=list(needed)
        while stack:
            i=stack.pop()
            if i in found:continue
            found.add(i);r=self.rows[i]
            if r['kind'] in ('expression','recurrence'):stack.extend(dependencies(r['ast'])-{i})
        return [{k:v for k,v in self.rows[i].items() if not k.startswith('_')} for i in sorted(found)]

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--base',type=pathlib.Path,required=True);ap.add_argument('--output',type=pathlib.Path,required=True);ap.add_argument('--source-rows',type=pathlib.Path);ap.add_argument('--recovered-parents',action='store_true');a=ap.parse_args()
    B=a.base;out=a.output;out.mkdir(parents=True,exist_ok=True);start=time.monotonic()
    ledger={r['id']:r for r in read(B/'data/coverage_ledger.jsonl')};baseline={i for i,r in ledger.items() if r['status']!='uncovered'}
    need(len(ledger)==401918 and len(baseline)==88646,'base coverage set mismatch')
    cat={r['id']:r for r in read(B/'inputs/uncovered_catalogue.jsonl.gz')}
    models=Models()
    for r in read(B/'inputs/scalar_models.jsonl.gz'):
        if r.get('integer_normalized') and r['id']!=114969:
            models.rows[r['id']]={'id':r['id'],'kind':'rational','offset':r['offset'],'p':r['p'],'q':r['q'],'source_sha256':r['source_sha256'],'evidence_status':'CONDITIONAL','parent_origin':'sealed scalar cohort'}
    for r in read(B/'data/new_sequence_models.jsonl'):
        models.rows[r['id']]={'id':r['id'],'kind':'legacy','offset':r['offset'],'model':r['model'],'source_sha256':r['source_sha256'],'evidence_status':'CONDITIONAL','parent_origin':'sealed recovery admissions'}
    # Recover actual executable baseline parents, without the old closure
    # engine's fixture shortcut. No stored term is returned as a model value.
    db=sqlite3.connect((D/'inputs/vi/source_excerpt.sqlite').resolve().as_uri()+'?mode=ro',uri=True)
    parent_checks=[]
    for i,(op,o,low) in seeds.SPECS.items():
        r=db.execute('select name,offset_first,terms,sha256 from sequence where id=?',(i,)).fetchone()
        need(i in baseline and r is not None and r[1]==o,'seed source binding')
        ts=[int(v) for v in r[2].split(',') if v.strip()]
        need([seeds.value(op,n) for n in range(o,o+len(ts))]==ts,'seed archived prefix mismatch')
        models.rows.setdefault(i,{'id':i,'kind':'seed','op':op,'offset':o,'lower':low,'source_sha256':r[3],'source_name':r[0],'source_terms':ts,'evidence_status':'CONDITIONAL','parent_origin':'VI exact source excerpt, elementary construction'})
        parent_checks.append({'id':i,'checked':len(ts)})
    db.close()
    if a.recovered_parents:
        for r in json.loads((D/'inputs/recovered_parent_models.json').read_text(encoding='utf-8')):
            need(r['id'] in baseline,'recovered parent outside baseline')
            need([seeds.value(r['op'],n) for n in range(r['offset'],r['offset']+len(r['source_terms']))]==r['source_terms'],'recovered parent source terms')
            models.rows.setdefault(r['id'],r)
    for fn,kind in [('anchors/anchor_models.json','inherited_named'),('anchors/recovery_models.json','inherited_named'),('support_v5/arithmetic/anchor_specifications.json','inherited_arithmetic')]:
        for r in json.loads((D/'inputs/vi'/fn).read_text(encoding='utf-8')):
            i=r['id'];m=r['model']
            if i not in baseline or i in models.rows or not m.get('integer_total') or i in (114969,227528,356036):continue
            # Model correctness and scope are inherited from the sealed proof;
            # only parents actually used in a new derivation are exported.
            models.rows[i]={'id':i,'kind':kind,'model':m,'offset':m['offset'],'lower':m.get('lower'),'source_sha256':r['source_sha256'],'source_name':r['name'],'source_terms':r.get('terms',[]),'evidence_status':'CONDITIONAL','parent_origin':'sealed VI '+fn}
    for r in models.rows.values():
        if r['kind']=='rational' and all(F(c)>=0 for c in r['p']) and all(F(c)<=0 for c in r['q'][1:]):r['lower']=0
    candidates={};source_reject=collections.Counter();context_exclusions=[]
    for r in read(a.source_rows or B/'inputs/source_rows.jsonl.gz'):
        i=r['id'];old=ledger[i]
        if i in baseline or old.get('gap_class') in ('explicit_quarantine','finite_full_dead','negative_or_missing_offset','fewer_than_five_archived_terms','metadata_model_no_terms'):continue
        if r['offset'] is None or r['offset']<0 or len(r['terms'])<5:continue
        need(r['source_sha256']==cat[i]['source_sha256']==old['source_sha256'],'source hash mismatch')
        need(r['name']==cat[i]['name'] and r['offset']==cat[i]['offset'] and len(r['terms'])==cat[i]['term_count'],'source metadata mismatch')
        clauses=[{'field':'N','body':r['name']}]+[{'field':'F',**f} for f in r['formula_rows']]
        contexts=uncertain_contexts(r['formula_rows'])
        decl=[]
        for c in clauses:
            if c['field']=='F' and contexts.get(c['source_ordinal']):
                source_reject['uncertain surrounding source context']+=1
                context_exclusions.append({'id':i,'source_sha256':r['source_sha256'],'source_clause':c,'context':contexts[c['source_ordinal']],'reason':'Conjectural/empirical source block; finite matching cannot promote it.'});continue
            if re.match(r'\s*(E\.?\s*g\.?\s*f\.?|exponential generating function)',c['body'],re.I):
                decl.append(('egf',c));continue
            if re.match(r'\s*(?:[Oo]?\.?g\.?\s*f\.?|generating function|ordinary generating function|Expansion of|Coefficients in)',c['body'],re.I):
                decl.append(('rational',c));continue
            if not re.match(r'\s*a\(n\)\s*=',c['body'],re.I):continue
            if re.search(r'\ba\(\s*n\s*-\s*\d+\s*\)',c['body'],re.I):
                decl.append((None,c));continue
            try:x=compile_sum(c['body']) if re.search(r'\b[Ss]um',c['body']) else direct(c['body'])
            except (Reject,ValueError,RecursionError) as e:source_reject[str(e)]+=1;continue
            decl.append((x,c))
        if decl:candidates[i]=(r,decl)
    admissions={};failures=[];rounds=[];reasons=collections.Counter()
    while True:
        before=len(admissions);round_id=len(rounds)+1;counts=collections.Counter()
        for candidate_index,(i,(r,decl)) in enumerate(sorted(candidates.items())):
            if candidate_index%5000==0:print('round',round_id,'candidate',candidate_index,'of',len(candidates),'id',i,'admissions',len(admissions),flush=True)
            if i in admissions:continue
            for x,c in decl:
                try:
                    recurrence=None;rational=None;egf=None
                    if x=='egf':
                        egf=compile_egf(c['body'],r['offset'],len(r['terms']));got=list(map(F,egf.pop('values')));x0=['egf',egf['egf_ast'],egf['stride']];refs=set()
                    elif x=='rational':
                        rational=compile_rational(c['body'],r['offset'],r['terms']);x0=['rational',rational['p'],rational['q']];refs=set()
                        got=list(map(F,legacy.series(rational['p'],rational['q'],len(r['terms']))))
                    elif x is None:
                        recurrence=compile_recurrence(c['body'],i,r['offset'],r['terms'],models.rows)
                        x0=recurrence['ast'];refs=set(recurrence['parent_ids'])
                        temp={'id':i,'kind':'recurrence','offset':r['offset'],**recurrence}
                        models.rows[i]=temp
                        try:got=[F(models.value(i,n)) for n in range(r['offset'],r['offset']+len(r['terms']))]
                        finally:
                            models.rows.pop(i,None)
                            models.cache={k:v for k,v in models.cache.items() if k[0]!=i}
                    else:
                        x0=x;need(validate(x,r['offset'],models.rows)=='Z','rational but no integrality certificate')
                        refs=dependencies(x);need(i not in refs,'cyclic source dependency')
                        got=[evaluate(x,n,models.value) for n in range(r['offset'],r['offset']+len(r['terms']))]
                    need(all(v.denominator==1 for v in got),'noninteger source value')
                    need(list(map(int,got))==r['terms'],'source coefficient mismatch')
                except (Reject,ArithmeticError,ValueError,RuntimeError,AssertionError) as e:
                    reason=str(e);counts[reason]+=1
                    if reason not in ('unavailable parent','rational but no integrality certificate') and len(failures)<10000:
                        failures.append({'id':i,'source_clause':c,'reason':reason,'scope':'declaration attempt, not impossibility'})
                    continue
                model_id='KCE:MODEL:'+digest([i,r['source_sha256'],x0])[:24]
                rec={'record_id':model_id,'id':i,'oeis_id':f'A{i:06d}','kind':'rational' if rational else ('recurrence' if recurrence else 'expression'),'ast':x0,'offset':r['offset'],'source_sha256':r['source_sha256'],'source_clause':c,'source_origin':r['origin'],'parent_ids':sorted(refs),'closure_round':round_id,'checked_terms':len(got),'evidence_status':'CONDITIONAL','mathematical_model_status':'EXACT','family':'rational_source_normalization' if rational else ('causal_integer_recurrence' if recurrence else ('acyclic_source_expression' if refs else 'total_integer_expression')),'proof_ref':'KCE-T01-T04','source_binding':'Conditional on the archived declaration and index convention; term comparisons are not a proof of source identity.'}
                if recurrence:rec.update(recurrence);rec['checked_recurrence_positions']=len(got)-len(recurrence['initial_values'])
                if rational:rec.update(rational)
                if egf:rec.update(egf);rec['kind']='egf';rec['family']='integral_Hurwitz_series'
                admissions[i]=rec;models.rows[i]=rec;counts['admitted']+=1;break
        rounds.append(dict(counts));print('closure round',round_id,'admissions',len(admissions),'new',len(admissions)-before,flush=True)
        reasons=counts
        if len(admissions)==before:break
    rows=[admissions[i] for i in sorted(admissions)]
    needed=set().union(*(set(r['parent_ids']) for r in rows)) if rows else set()
    parents=[r for r in models.export(needed) if r['id'] not in admissions]
    source_rows=[candidates[i][0] for i in sorted(admissions)]
    for filename,records in [('models.jsonl',rows),('sources.jsonl',source_rows),('parents.jsonl',parents),('rejections.jsonl',failures)]:
        (out/filename).write_text(''.join(canonical(r)+'\n' for r in records),encoding='utf-8')
    (out/'baseline_covered_ids.json').write_text(json.dumps(sorted(baseline))+'\n')
    (out/'new_ids.json').write_text(json.dumps(sorted(admissions))+'\n')
    (out/'source_context_exclusions.jsonl').write_text(''.join(canonical(r)+'\n' for r in context_exclusions),encoding='utf-8')
    summary={'baseline_covered':len(baseline),'population':len(ledger),'candidate_labels_with_parsed_expressions':len(candidates),'new_covered':len(rows),'covered_union':len(baseline|admissions.keys()),'source_identity_status':'CONDITIONAL','new_family_counts':dict(collections.Counter(r['family'] for r in rows)),'closure_rounds':rounds,'last_round_rejections':dict(reasons),'parse_rejections':dict(source_reject),'checked_term_positions':sum(r['checked_terms'] for r in rows),'parent_models_exported':len(parents),'elapsed_seconds':time.monotonic()-start,'status':'producer result; independent verification pending'}
    (out/'summary.json').write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps({k:v for k,v in summary.items() if k not in ('closure_rounds','last_round_rejections','parse_rejections')}),flush=True)
if __name__=='__main__':main()
