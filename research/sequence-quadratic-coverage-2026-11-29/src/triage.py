"""Read-only population triage; candidate counts are not admissions."""
import collections,gzip,hashlib,importlib.util,json,pathlib,re,sys
D=pathlib.Path(__file__).resolve().parents[1];R=D.parent.parent
for p in json.loads((D/'INPUT_SHA256.json').read_bytes())['files']:assert hashlib.sha256((R/p['path']).read_bytes()).hexdigest()==p['sha256']
sys.path.insert(0,str(R/'workspaces/continuation_04_full_source_coverage/src'))
spec=importlib.util.spec_from_file_location('prior_context',R/'workspaces/continuation_04_full_source_coverage/src/source_context.py');m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
covered=set(json.loads((R/'workspaces/continuation_04_full_source_coverage/data/union_covered_ids.json').read_bytes()))
counts=collections.Counter();samples=[];ids=set()
with gzip.open(R/'workspaces/continuation_03_source_recovery/results/recovery_v2/source_rows.jsonl.gz','rt',encoding='utf-8') as f:
    for line in f:
        row=json.loads(line);counts['source_windows']+=1
        if row['id'] in covered:continue
        counts['uncovered_windows']+=1
        if row['offset'] is None or row['offset']<0 or len(row['terms'])<5:continue
        contexts=m.uncertain_contexts(row['formula_rows'])
        for c in row['formula_rows']:
            body=c['body']
            if not re.match(r'\s*a\(n\)\s*=',body,re.I) or not re.search(r'\bsqrt\s*\(',body,re.I) or not re.search(r'\b(floor|ceil|ceiling)\s*\(',body,re.I):continue
            counts['literal_floor_sqrt_clauses']+=1
            if contexts.get(c['source_ordinal']):counts['context_excluded_clauses']+=1;continue
            ids.add(row['id']);counts['candidate_clauses']+=1
            if len(samples)<120:samples.append({'id':row['id'],'offset':row['offset'],'body':body,'source_sha256':row['source_sha256']})
result={'status':'triage only; no admissions','counts':dict(counts),'candidate_labels':len(ids),'samples_are_input_order_prefix':True,'samples':samples}
(D/'results/triage.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8');print(json.dumps({k:v for k,v in result.items() if k!='samples'}))
