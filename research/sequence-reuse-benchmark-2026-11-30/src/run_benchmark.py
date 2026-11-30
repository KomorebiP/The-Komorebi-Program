"""Predeclared SRB exact word checks and complete-codec cost comparison."""
import argparse,collections,gzip,hashlib,json,sys,time
from pathlib import Path
import reuse_codec as producer
import literal_codec as literal
import check_reuse as independent
ROOT=Path(__file__).resolve().parents[1]
PREFIXES=[1,8,32,128,256,512]
SUPPORT={'literal':['src/literal_codec.py','data/literal-proof.md'],'bank':['src/reuse_codec.py','src/check_reuse.py','PROOFS_CODEC.md']}
def write_new(path,obj):
 path.parent.mkdir(parents=True,exist_ok=True)
 with path.open('xb') as f:f.write(producer.canonical(obj)+b'\n')
def supports(kind):return [dict(path=n,sha256=hashlib.sha256((ROOT/n).read_bytes()).hexdigest(),bytes=(ROOT/n).stat().st_size) for n in SUPPORT[kind]]
def local_costs(bundle,common):
 raw=producer.canonical(bundle);parts={k:len(producer.canonical(bundle[k])) for k in ['sources','bank','targets','tasks']};parts['other_envelope']=len(raw)-sum(parts.values())
 return dict(parts,bundle_bytes=len(raw),support_bytes=sum(r['bytes'] for r in bundle['support']),common_input_bytes=len(producer.canonical(common)) if common else 0,complete_logical_bytes=len(raw)+sum(r['bytes'] for r in bundle['support'])+(len(producer.canonical(common)) if common else 0),support_authenticated=True)
def compare(partition,tasks,models,bank,matches,context,out):
 common={sid:models[sid] for sid in sorted({t['source'] for t in tasks})} if context=='source-preloaded' else {}
 codes={};metrics={};files={};diagnostics=[];stem=partition+'-'+context+'-n%04d'%len(tasks)
 for kind in ['literal','bank']:
  code=literal.encode(tasks,models,common,supports(kind)) if kind=='literal' else producer.encode(tasks,models,common,supports(kind),bank,matches,diagnostics)
  decoded=independent.decode_bundle(code,common=common,expected_models=models,root=ROOT)
  assert decoded==[models[t['target']] for t in tasks],(partition,kind,'round trip')
  if kind=='literal':assert literal.decode(code,common)==decoded
  expected=local_costs(code,common);measured=independent.costs(code,common=common,root=ROOT)
  assert measured==expected,(kind,'independent cost disagreement',measured,expected)
  codes[kind]=code;metrics[kind]=measured;file=out/'bundles'/(stem+'-'+kind+'.json');write_new(file,code);files[kind]=file.relative_to(ROOT).as_posix()
 common_file=None
 if common:
  file=out/'common'/(stem+'.json');write_new(file,common);common_file=file.relative_to(ROOT).as_posix()
 entries=codes['bank']['targets'];used={e['operator'] for e in entries.values() if e['kind']=='advance'}
 return dict(partition=partition,context=context,prefix=len(tasks),task_count=len(tasks),literal=metrics['literal'],bank=metrics['bank'],savings_bytes=metrics['literal']['complete_logical_bytes']-metrics['bank']['complete_logical_bytes'],matched_tasks=sum(bool(matches[t['id']]['matches']) for t in tasks),encoded_targets=sum(e['kind']=='advance' for e in entries.values()),literal_fallbacks=sum(e['kind']=='literal' for e in entries.values()),source_references=sum(e['kind']=='source' for e in entries.values()),unique_targets=len(entries),unique_sources=len(codes['bank']['sources']),preloaded_sources=len(common),unused_operators=sorted(set(bank)-used),restoration_bytes=sum(len(producer.canonical(e['restorer'])) for e in entries.values() if e['kind']=='advance'),encoding_refusals=diagnostics,files=files,common_file=common_file)
def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--output',type=Path,required=True);a=ap.parse_args();a.output=a.output.resolve();out=a.output.parent;assert not a.output.exists(),'preserve results';start=time.monotonic()
 selection=json.loads((ROOT/'data/tasks.json').read_bytes());subset=json.loads((ROOT/'data/models.json').read_bytes());models=subset['models'];bank=json.loads((ROOT/'data/bank.json').read_bytes());assert len(bank)==8
 # Reference corpus authenticates evaluation truth only. It is never supplied
 # to either decoder as undeclared side information.
 source=ROOT/'inputs/rational-models.jsonl.gz';assert hashlib.sha256(source.read_bytes()).hexdigest()==producer.SHA
 raw={}
 with gzip.open(source,'rt',encoding='utf-8') as f:
  for row in map(json.loads,f):
   mid='A%06d'%row['id']
   if mid in models:raw[mid]=dict(id=mid,offset=row['offset'],p=list(map(str,row['p'])),q=list(map(str,row['q'])))
 assert raw==models,'subset differs from exact archived presentations'
 all_tasks=sum([selection[k] for k in ['training','heldout','calibration']],[]);assert len(all_tasks)==648
 matches={};checks=0;cap_controls=[]
 for task in all_tasks:
  row=producer.find_matches(task,models,bank);independent_matches=[]
  for oid,op in bank.items():
   if independent.verify_word(models[task['source']],models[task['target']],op):independent_matches.append(oid)
   checks+=1
  assert sorted(row['matches'])==sorted(independent_matches),(task['id'],'independent word mismatch')
  if row['refused']:cap_controls.append(row)
  matches[task['id']]=row
 with (out/'checks.jsonl').open('xb') as f:
  for t in all_tasks:f.write(producer.canonical(matches[t['id']])+b'\n')
 groups={}
 for group in ['training','heldout','calibration']:
  counts=collections.Counter(matches[t['id']]['status'] for t in selection[group]);groups[group]=dict(tasks=len(selection[group]),matched=counts['matched'],no_match=counts['no-match-in-frozen-eight'],unavailable=counts['unavailable'])
 assert groups['calibration']['matched']==8,'known positive calibration not reproduced'
 prefixes=[compare('heldout',selection['heldout'][:n],models,bank,matches,context,out) for context in ['standalone','source-preloaded'] for n in PREFIXES]
 training=[compare('training',selection['training'],models,bank,matches,context,out) for context in ['standalone','source-preloaded']]
 calibration=[compare('calibration',selection['calibration'],models,bank,matches,context,out) for context in ['standalone','source-preloaded']]
 result=dict(schema='SRB01-benchmark-v1',checkpoint='SRB-01',author='Komorebi P.',status='PASS',source_identity='CONDITIONAL',new_oeis_labels=0,summary=dict(training_tasks=128,heldout_tasks=512,calibration_tasks=8,bank_size=8,heldout_outcomes=groups['heldout'],groups=groups,independent_word_assertion_events=checks,raw_models_authenticated=len(models),resource_refusals=len(cap_controls),scope='Retrospective fixed-model codec evaluation. No OEIS source admission, all-bank census, unrestricted compression or historical novelty claim.'),prefixes=prefixes,training=training,calibration=calibration,full_corpus_available_baseline=dict(additional_target_model_bytes=0,interpretation='If the full target corpus is already decoder side information, existing target IDs suffice; operator reconstruction does not improve retrieval. The reference corpus is not decoder side information in the two measured codec contexts.'),reproducibility=dict(reference_archive_bytes=source.stat().st_size,reference_archive_sha256=producer.SHA,research_zip_bytes='Measured separately after sealing; not a logical codec total'),elapsed_seconds=round(time.monotonic()-start,3))
 write_new(a.output,result)
 print(json.dumps(dict(status=result['status'],groups=groups,word_assertions=checks,elapsed_seconds=result['elapsed_seconds'],final_costs=[{k:r[k] for k in ['context','prefix','savings_bytes','matched_tasks','encoded_targets']} for r in prefixes if r['prefix']==512])))
if __name__=='__main__':main()
