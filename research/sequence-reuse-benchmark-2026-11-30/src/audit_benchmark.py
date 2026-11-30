"""SRB-01 independent match/greedy audit and forced advance-path control.

The original benchmark is read-only. Only the eight forced constructions call
producer.bank_entry; all word decisions, regenerated choices, decoding and cost
checks use the independent checker. Requires a declared bounded parent run.
"""
from __future__ import annotations
import argparse
from collections import Counter
import copy
import gzip
import hashlib
import importlib.util
import json
from pathlib import Path, PurePosixPath
import time
import check_reuse as check

GROUPS=('training','heldout','calibration')

def require(test,reason):
    if not test:raise ValueError(reason)

def digest(raw):return hashlib.sha256(raw).hexdigest()

def read(path):return json.loads(Path(path).read_bytes())

def report_bytes(value):
    """Audit timings may be floats; they are not codec mathematical payload."""
    return json.dumps(value,sort_keys=True,separators=(',',':'),ensure_ascii=False,allow_nan=False).encode('utf-8')

def relative_name(root,name):
    require(type(name) is str,'relative artifact name required')
    for prefix in ('workspaces/continuation_13_operator_reuse/','workspaces/'+Path(root).name+'/'):
        if name.startswith(prefix):name=name[len(prefix):];break
    parts=PurePosixPath(name).parts
    require(parts and name=='/'.join(parts) and not name.startswith('/') and '\\' not in name and all(p not in ('.','..') and ':' not in p for p in parts),'unsafe artifact path')
    return name

def safe_path(root,name):
    name=relative_name(root,name);parts=PurePosixPath(name).parts
    base=Path(root).resolve();path=base.joinpath(*parts)
    require(path.resolve().is_relative_to(base) and path.is_file() and not path.is_symlink(),'artifact missing or outside root: '+name)
    return path

def redaction_map(root):
    file=Path(root)/'PUBLICATION_REDACTIONS.json'
    if not file.is_file():return {}
    rows=read(file).get('files');require(type(rows) is list,'public redaction map files')
    out={}
    for row in rows:
        name=relative_name(root,row['path'])
        # Only receipt/log artifacts may have public path-prefix derivatives.
        # Mathematical inputs, source code and logical support are never exempt.
        require(name.startswith('results/') and name.endswith(('.json','.log','.txt')),'non-receipt redaction mapping forbidden')
        require(name not in out,'duplicate public redaction mapping')
        for key in ('local_original_sha256','public_sha256'):
            require(type(row.get(key)) is str and len(row[key])==64 and all(c in '0123456789abcdef' for c in row[key]),'public redaction digest')
        out[name]=row
    return out

def check_manifest(root,path):
    m=read(path);require(m['schema_version']==2 and m['run']['status']=='completed' and m['run']['exit_status']==0,'baseline manifest not completed')
    require(all(r.get('passed') is True for r in m['checks']),'baseline manifest failed check')
    mapping=redaction_map(root);mapped=set()
    def match(name,expected,actual):
        if actual==expected:return
        local=relative_name(root,name);row=mapping.get(local)
        require(row is not None and expected==row['local_original_sha256'] and actual==row['public_sha256'],'artifact hash changed without exact public derivative: '+local)
        mapped.add(local)
    for row in m['input_artifacts']:
        actual=digest(safe_path(root,row['path']).read_bytes())
        require(row['sha256']==row['sha256_after'],'original run input changed: '+row['path'])
        match(row['path'],row['sha256'],actual)
    for row in m['outputs']:
        match(row['path'],row['sha256'],digest(safe_path(root,row['path']).read_bytes()))
    own=Path(path).resolve().relative_to(Path(root).resolve()).as_posix();actual=digest(Path(path).read_bytes())
    if own in mapping and actual==mapping[own]['public_sha256'] and actual!=mapping[own]['local_original_sha256']:mapped.add(own)
    return {'status':'PASS','sha256':actual,'inputs':len(m['input_artifacts']),'outputs':len(m['outputs']),'run':m['run'],'mapped_public_receipt_paths':sorted(mapped),'raw_receipt_bytes_identical':not mapped}

def support(root,profile):
    return [{'path':name,'sha256':digest((Path(root)/name).read_bytes()),'bytes':len((Path(root)/name).read_bytes())} for name in check.SUPPORT[profile]]

def wire_tasks(tasks):return [{k:t[k] for k in ('id','source','target')} for t in tasks]

def envelope(profile,tasks,bank,descriptions):
    return {'schema':'SRB01-bundle-v1','author':'Komorebi P.','profile':profile,'dataset_sha256':check.DATASET_SHA,'index_scope':check.INDEX,'support':copy.deepcopy(descriptions),'tasks':wire_tasks(tasks),'sources':{},'bank':copy.deepcopy(bank) if profile=='bank' else {},'targets':{}}

def independent_entry(source,target,op):
    """Separate canonical reduction/restoration, never producer.bank_entry."""
    pc,qc=check.apply_word(source,op)
    h=check.exact_div(check.parse_poly(target['q']),qc)
    require(check.multiply(h,pc)==check.parse_poly(target['p']) and check.multiply(h,qc)==check.parse_poly(target['q']),'independent raw restorer')
    return {'kind':'advance','sha256':check.model_sha(target),'source':source['id'],'operator':op['id'],'offset':target['offset'],'p_length':len(target['p']),'q_length':len(target['q']),'restorer':list(map(str,h))}

def regenerate(profile,tasks,models,common,bank,descriptions,matches):
    """Reapply the frozen contract's target-order, cost and tie rules."""
    out=envelope(profile,tasks,bank,descriptions)
    by_target={}
    for task in tasks:by_target.setdefault(task['target'],[]).append(task)
    for tid in sorted(by_target):
        target=models[tid]
        literal={'kind':'literal','sha256':check.model_sha(target),'model':copy.deepcopy(target)}
        def increment(entry):return len(check.canonical({**out['targets'],tid:entry}))-len(check.canonical(out['targets']))
        choices=[((increment(literal),0,'',''),literal,None)]
        available={**common,**out['sources']}
        if tid in available:
            ref={'kind':'source','sha256':check.model_sha(target),'source':tid}
            choices.append(((increment(ref),1,tid,''),ref,None))
        if profile=='bank':
            for task in by_target[tid]:
                sid=task['source']
                for oid in matches[task['id']]:
                    entry=independent_entry(models[sid],target,bank[oid])
                    extra=0 if sid in available else len(check.canonical({**out['sources'],sid:models[sid]}))-len(check.canonical(out['sources']))
                    # Literal wins a tie; other entries are ordered by source
                    # then operator ID, as declared before outcome inspection.
                    choices.append(((increment(entry)+extra,1,sid,oid),entry,None if sid in available else models[sid]))
        chosen=min(choices,key=lambda row:row[0])
        out['targets'][tid]=chosen[1]
        if chosen[2] is not None:out['sources'][chosen[2]['id']]=copy.deepcopy(chosen[2])
    return out

def authenticate_models(root):
    data=read(Path(root)/'data/models.json');models=data['models'];wanted=set(models)
    require(data['dataset_sha256']==check.DATASET_SHA,'subset dataset SHA')
    raw=(Path(root)/'inputs/rational-models.jsonl.gz').read_bytes()
    require(digest(raw)==check.DATASET_SHA,'raw archive SHA')
    actual={};canonical_ids={}
    for row in map(json.loads,gzip.decompress(raw).splitlines()):
        mid='A%06d'%row['id']
        if mid in wanted:
            actual[mid]={'id':mid,'offset':row['offset'],'p':list(map(str,row['p'])),'q':list(map(str,row['q']))}
            canonical_ids[mid]=row['canonical_object_id']
    require(actual==models and canonical_ids==data['canonical_ids'],'subset raw/canonical archive binding')
    for model in models.values():check.validate_model(model)
    return models,canonical_ids

def decision_audit(tasks,models,bank,records):
    ordered=sum([tasks[g] for g in GROUPS],[])
    require(len(records)==len(ordered) and [r['task_id'] for r in records]==[t['id'] for t in ordered],'word record set/order')
    matches={};decisions=0
    for task,row in zip(ordered,records):
        require(row['source']==task['source'] and row['target']==task['target'],'word record endpoints')
        independent=[]
        for oid,op in bank.items():
            if check.verify_word(models[task['source']],models[task['target']],op):independent.append(oid)
            decisions+=1
        require(row['matches']==independent and row['checked_ops']==8 and row['refused']==[],'independent eight-word decisions changed')
        require(row['status']==('matched' if independent else 'no-match-in-frozen-eight'),'word status changed')
        matches[task['id']]=independent
    return matches,decisions

def force_bundles(tasks,models,bank,descriptions,matches,construct_entry,root):
    """One separate bank/explicit-source bundle per calibration task."""
    bundles=[];reports=[]
    for task in tasks:
        oid=next((o for o in bank if o in matches[task['id']]),None)
        require(oid is not None,'calibration lost its known-positive word')
        source,target=models[task['source']],models[task['target']]
        entry=construct_entry(source,target,bank[oid])
        require(entry.get('kind')=='advance' and entry['source']==task['source'] and entry['operator']==oid,'forced construction word/endpoint mismatch')
        bundle=envelope('bank',[task],bank,descriptions)
        bundle['sources']={source['id']:copy.deepcopy(source)};bundle['targets']={target['id']:entry}
        decoded=check.decode_bundle(bundle,common={},expected_models=models,root=root)
        require(decoded==[target],'forced advance raw roundtrip')
        measured=check.costs(bundle,common={},root=root)
        bundles.append(bundle)
        reports.append({'task_id':task['id'],'source':source['id'],'target':target['id'],'operator':oid,'source_model_sha256':check.model_sha(source),'target_model_sha256':check.model_sha(decoded[0]),'target_offset':target['offset'],'raw_lengths':[len(target['p']),len(target['q'])],'raw_roundtrip':'PASS','costs':measured})
    return bundles,reports

def load_constructor(root):
    spec=importlib.util.spec_from_file_location('srb01_forced_construction_only',Path(root)/'src/reuse_codec.py')
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    return module.bank_entry

def audit(root,output=None):
    root=Path(root).resolve();started=time.monotonic();baseline=root/'results/benchmark-v1'
    if output is not None:
        output=Path(output).resolve()
        require(not output.is_relative_to(baseline.resolve()),'audit output must not modify the original benchmark member set')
        require(not output.exists() and not output.with_name('forced-advance-bundle.json').exists(),'preserve earlier audit artifacts')
    fingerprints={p.relative_to(root).as_posix():digest(p.read_bytes()) for p in baseline.rglob('*') if p.is_file()}
    manifest=check_manifest(root,baseline/'manifest.json');bench=read(baseline/'benchmark.json')
    require(bench['status']=='PASS' and bench['source_identity']=='CONDITIONAL' and bench['new_oeis_labels']==0,'baseline outcome/domain')
    tasks=read(root/'data/tasks.json');models,canonical_ids=authenticate_models(root)
    require({g:len(tasks[g]) for g in GROUPS}=={'training':128,'heldout':512,'calibration':8},'frozen group counts')
    groups={g:{canonical_ids[t[k]] for t in tasks[g] for k in ('source','target')} for g in GROUPS}
    require(all(not (groups[a]&groups[b]) for i,a in enumerate(GROUPS) for b in GROUPS[i+1:]),'canonical split leakage')
    receipt=read(root/'results/selection.json')
    require(receipt['status']=='PASS' and receipt['bank_evaluation_executed'] is False and tasks['selection']['blind_selection_completed_before_bank_parse'] is True,'blind selection provenance')
    blind={g:tasks[g] for g in ('training','heldout')}
    require(digest(check.canonical(blind))==receipt['blind_selection_sha256']==tasks['selection']['blind_selection_sha256'],'blind selection commitment')
    bank=read(root/'data/bank.json');require(bank==check.frozen_bank(),'frozen eight descriptors')
    records=[json.loads(line) for line in (baseline/'checks.jsonl').read_bytes().splitlines()]
    matches,decisions=decision_audit(tasks,models,bank,records)
    require(decisions==5184,'word decision range')
    matched={g:sum(bool(matches[t['id']]) for t in tasks[g]) for g in GROUPS}
    require(matched=={'training':0,'heldout':0,'calibration':8},'declared null/control result changed')
    comparisons=bench['prefixes']+bench['training']+bench['calibration'];roundtrips=0;cost_checks=0;regenerated=0
    decompositions=[]
    for row in comparisons:
        selected=tasks[row['partition']][:row['prefix']]
        require(len(selected)==row['prefix'] and row['context'] in ('standalone','source-preloaded'),'comparison prefix/context')
        common={sid:models[sid] for sid in sorted({t['source'] for t in selected})} if row['context']=='source-preloaded' else {}
        if row['common_file']:require(read(safe_path(root,row['common_file']))==common,'common input payload changed')
        else:require(not common,'common payload missing')
        measured={}
        for profile in ('literal','bank'):
            bundle=read(safe_path(root,row['files'][profile]))
            require(check.decode_bundle(bundle,common,models,root)==[models[t['target']] for t in selected],'baseline complete raw roundtrip')
            roundtrips+=1
            expected=regenerate(profile,selected,models,common,bank,support(root,profile),matches)
            require(check.canonical(bundle)==check.canonical(expected),'frozen greedy/literal encoding changed')
            regenerated+=1;measured[profile]=check.costs(bundle,common,root)
            require(measured[profile]==row[profile],'complete independent cost mismatch');cost_checks+=1
        literal,encoded=measured['literal'],measured['bank']
        require(row['savings_bytes']==literal['complete_logical_bytes']-encoded['complete_logical_bytes'],'savings sign/arithmetic')
        delta={k:encoded[k]-literal[k] for k in ('sources','bank','targets','tasks','other_envelope','support_bytes','common_input_bytes')}
        require(delta=={'sources':0,'bank':483,'targets':0,'tasks':0,'other_envelope':110,'support_bytes':21931,'common_input_bytes':0},'null excess decomposition changed')
        require(-row['savings_bytes']==sum(delta.values())==22524 and row['encoded_targets']==0,'null policy outcome changed')
        decompositions.append({'partition':row['partition'],'context':row['context'],'prefix':row['prefix'],'bank_excess_bytes':22524,'components':delta})
    require((len(comparisons),roundtrips,cost_checks,regenerated)==(16,32,32,32),'complete bundle comparison range')
    descriptions=support(root,'bank')
    bundles,forced=force_bundles(tasks['calibration'],models,bank,descriptions,matches,load_constructor(root),root)
    require(len(forced)==8,'forced calibration range')
    require(fingerprints=={p.relative_to(root).as_posix():digest(p.read_bytes()) for p in baseline.rglob('*') if p.is_file()},'original benchmark modified')
    result={'schema':'SRB01-benchmark-audit-v1','record_id':'SRB01:benchmark-audit:v1','author':'Komorebi P.','status':'PASS','source_identity':'CONDITIONAL','new_oeis_labels':0,
        'baseline_manifest':manifest,'raw_models_authenticated':len(models),'independent_word_decisions':decisions,'matched_tasks':matched,'main_bundles_roundtripped':roundtrips,'main_cost_partitions_checked':cost_checks,'comparison_rows':16,'independent_greedy_or_literal_regenerations':regenerated,
        'negative_excess_decompositions':decompositions,'forced_calibration_advance_bundles':len(bundles),'forced_calibration':forced,'forced_bundle_sha256':digest(check.canonical(bundles)+b'\n'),'forced_bundle_hash_encoding':'canonical JSON plus final LF',
        'forced_interpretation':'Separate known-positive path audit; one forced advance bundle per calibration task. These bundles do not replace the original greedy choices, costs, task selection or held-out result.',
        'original_benchmark_unchanged':True,'original_benchmark_file_sha256':fingerprints,'elapsed_seconds':round(time.monotonic()-started,3)}
    if output is not None:
        artifact=output.with_name('forced-advance-bundle.json')
        require(output!=artifact and not output.exists() and not artifact.exists(),'preserve earlier audit artifacts')
        if (root/'MANIFEST_SHA256.json').is_file():require(not output.is_relative_to(root),'sealed packet: output must be outside root')
        output.parent.mkdir(parents=True,exist_ok=True)
        with artifact.open('xb') as stream:stream.write(check.canonical(bundles)+b'\n')
        with output.open('xb') as stream:stream.write(report_bytes(result)+b'\n')
    return result

def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--root',type=Path,default=Path(__file__).resolve().parents[1]);parser.add_argument('--output',type=Path,required=True);args=parser.parse_args()
    result=audit(args.root,args.output)
    print(json.dumps({k:result[k] for k in ('status','independent_word_decisions','matched_tasks','main_bundles_roundtripped','main_cost_partitions_checked','independent_greedy_or_literal_regenerations','forced_calibration_advance_bundles','original_benchmark_unchanged','elapsed_seconds')}))

if __name__=='__main__':main()
