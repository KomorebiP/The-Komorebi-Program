"""Portable SBC-01 replay. Python 3.10+, standard library, no downloads.

Default: check packet manifest when present, pinned archive, 17 certificates,
bounded-unavailable records and fresh rejection mutations. --node additionally
executes the Node unit suites and declared JavaScript archive pilot explicitly.
"""
from __future__ import annotations
import argparse
from collections import Counter
import copy
from fractions import Fraction
import hashlib
import json
from pathlib import Path, PurePosixPath
import subprocess
import sys
import tempfile

import check_browser_certificate as checker

ROOT=Path(__file__).resolve().parents[1]
EXPECTED_MODES={'causal':2,'full':4,'tail':11}
NON_CLAIM='Every unavailable result is bounded by the stated input, basis or engineering caps; no general nonmembership or impossibility is established.'

def require(condition,reason):
    if not condition:raise ValueError(reason)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def read_json(path):
    return json.loads(Path(path).read_bytes())

def manifest_check(root):
    """Authenticate the complete scientific member set before model checking."""
    root=Path(root).resolve();path=root/'MANIFEST_SHA256.json'
    if not path.is_file():
        return {'present':False,'files_checked':0,'status':'absent; local unsealed replay'}
    manifest=read_json(path);rows=manifest.get('files')
    require(type(rows) is list,'manifest files list required')
    listed=set()
    for row in rows:
        require(type(row) is dict and type(row.get('path')) is str,'invalid manifest row')
        name=row['path'];parts=PurePosixPath(name).parts
        require(parts and name=='/'.join(parts) and all(p not in ('.','..') and ':' not in p for p in parts) and not name.startswith('/') and '\\' not in name,'unsafe manifest member path')
        require(name!='MANIFEST_SHA256.json' and name not in listed,'duplicate/self manifest member')
        listed.add(name);member=root.joinpath(*parts)
        require(not member.is_symlink() and member.is_file(),'manifest member missing or linked: '+name)
        require(member.resolve().is_relative_to(root),'manifest member outside packet')
        require(type(row.get('size_bytes')) is int and row['size_bytes']>=0,'manifest size required: '+name)
        require(type(row.get('sha256')) is str and len(row['sha256'])==64,'manifest digest required: '+name)
        raw=member.read_bytes()
        require(len(raw)==row['size_bytes'] and sha(raw)==row['sha256'],'manifest member changed: '+name)
    actual={p.relative_to(root).as_posix() for p in root.rglob('*') if p.is_file() and '__pycache__' not in p.parts and p.suffix!='.pyc'}
    require(actual==listed|{'MANIFEST_SHA256.json'},'manifest member set changed')
    return {'present':True,'files_checked':len(rows),'status':'PASS','manifest_sha256':sha(path.read_bytes())}

def recost(cert):
    """Recompute SBC costs after a mutation; a stale byte field is no oracle."""
    parts={'source':checker.compact(cert['source']),'target':checker.compact(cert['target']),
        'operator':checker.compact(cert['causal'] if cert['mode']=='causal' else cert['operators']),
        'boundary':0 if cert['mode']=='causal' else checker.compact(cert['residuals'])+checker.compact(cert['boundary'])}
    value=dict(parts,other_payload=0,full_payload=0,encoding=checker.ENCODING,accounting=checker.ACCOUNTING)
    cert['description_bytes']=value
    for _ in range(16):
        total=checker.compact(cert);other=total-sum(parts.values())
        if value['full_payload']==total and value['other_payload']==other:return
        value['full_payload']=total;value['other_payload']=other
    raise ValueError('replay mutation cost fixed point failed')

def selection_key(entry):
    mode=entry['options']['mode'];a,b=entry['source'],entry['target']
    require(type(a) is type(b) is int and mode in ('causal','full','tail'),'invalid selection endpoint/mode')
    k=d=e=0
    if mode!='causal':
        k=entry['options'].get('max_shift',3);d=entry['options'].get('max_degree',3)
        e=entry['options'].get('residual_degree',4) if mode=='tail' else 0
    return a,b,mode,k,d,e

def certificate_key(cert):
    b=cert['basis']
    return cert['source']['archive_id'],cert['target']['archive_id'],cert['mode'],0 if b is None else b['max_shift'],0 if b is None else b['max_degree'],0 if b is None else b['residual_degree']

def check_unavailable(obj,selection):
    require(obj.get('schema')=='SBC01-obstructions-v1' and obj.get('record_id')=='SBC01:bounded-unavailable:v1','obstruction schema')
    require(obj.get('author')=='Komorebi P.' and obj.get('source_identity')=='CONDITIONAL' and obj.get('non_claim')==NON_CLAIM,'unavailable bounded interpretation')
    rows=obj.get('requests');require(type(rows) is list and len(rows)==7,'seven unavailable records required')
    expected={e['record_id']:e for e in selection['requests'] if e['expected_status']=='unavailable'}
    require(len(expected)==7,'unavailable selection count')
    visited=set()
    for row in rows:
        rid=row['record_id'];require(rid in expected and rid not in visited,'unavailable request identity')
        visited.add(rid);entry=expected[rid]
        for key in ('source','target','options','kind','expected_status'):
            require(row.get(key)==entry[key],'unavailable selection binding: '+key)
        result=row.get('result',{})
        require(result.get('status')=='unavailable' and row.get('expected_matched') is True,'unavailable outcome promoted or mismatched')
        require(type(result.get('reason')) is str and 0<len(result['reason'])<=1024 and 'certificate' not in result,'unavailable reason/certificate')
    require(visited==set(expected),'missing unavailable request')
    return {'records_checked':len(rows),'status':'PASS','interpretation':NON_CLAIM}

def verify_subset(root,models):
    subset=read_json(root/'data/pilot-models.json');seen=set()
    for row in subset['models']:
        require(type(row['id']) is str and len(row['id'])==7 and row['id'].startswith('A') and row['id'][1:].isdigit(),'subset model ID')
        i=int(row['id'][1:]);require(i not in seen,'duplicate subset model');seen.add(i)
        actual=models[i]
        require(row['offset']==actual['offset'] and row['p']==list(map(str,actual['p'])) and row['q']==list(map(str,actual['q'])),'subset raw model changed')
    return len(seen)

def mutation_checks(certificates,models,reference):
    counts={'offset':0,'word':0,'cutoff':0}
    def rejected(bad):
        recost(bad);out=checker.verify_certificate(bad,models,reference)
        require(not out['valid'] and 'byte accounting' not in out.get('reason',''),'replay mutation was accepted or rejected only by stale cost')
    for cert in certificates:
        bad=copy.deepcopy(cert);bad['source']['offset']+=1;rejected(bad);counts['offset']+=1
    for mode in ('full','tail'):
        candidates=[c for c in certificates if c['mode']==mode and any(c['operators'])]
        require(candidates,'missing operator mutation fixture: '+mode)
        bad=copy.deepcopy(candidates[0]);term=next(t for lane in bad['operators'] for t in lane)
        term['coefficient']=str(Fraction(term['coefficient'])+1);rejected(bad);counts['word']+=1
    candidates=[c for c in certificates if c['mode']=='tail' and c['boundary']['lane_cutoff']>0]
    require(candidates,'missing nonzero boundary mutation fixture')
    bad=copy.deepcopy(candidates[0]);bad['boundary']['minimal_local_cutoff']+=1;rejected(bad);counts['cutoff']+=1
    return counts

def default_replay(root=ROOT,run_mutations=True):
    root=Path(root).resolve();manifest=manifest_check(root)
    reference=checker.load_reference();models=checker.read_models(root/'inputs/rational-models.jsonl.gz')
    subset_count=verify_subset(root,models)
    selection=read_json(root/'data/pilot-pairs.json')
    require(selection.get('schema')=='SBC01-pilot-selection-v1' and selection.get('author')=='Komorebi P.','pilot selection schema')
    require(len(selection['requests'])==24 and len({r['record_id'] for r in selection['requests']})==24,'pilot request count/IDs')
    expected=Counter(selection_key(e) for e in selection['requests'] if e['expected_status']=='constructed')
    require(sum(expected.values())==17,'constructed selection count')
    paths=sorted((root/'data/certificates').glob('*.json'));require(len(paths)==17,'expected seventeen certificate files')
    certs=[];proofs=[];records=set()
    for path in paths:
        require(not path.is_symlink() and path.stat().st_size<=1048576,'certificate file frame/link cap')
        cert=read_json(path);require(cert.get('record_id') not in records,'duplicate certificate record')
        records.add(cert.get('record_id'));proof=checker.verify_certificate(cert,models,reference)
        require(proof['valid'] and proof['bindingsChecked'] and proof['archived_bindings'],'certificate failed: '+path.name+'; '+proof.get('reason','unbound'))
        certs.append(cert);proofs.append(proof)
    require(Counter(certificate_key(c) for c in certs)==expected,'certificate set differs from declared successful requests')
    modes=dict(Counter(p['mode'] for p in proofs));require(modes==EXPECTED_MODES,'certificate mode counts')
    identities=sum(p['exactIdentities'] for p in proofs);boundaries=sum(p['rawBoundaryChecks'] for p in proofs)
    require((identities,boundaries)==(62,52),'certificate assertion counts changed')
    unavailable=check_unavailable(read_json(root/'data/obstructions.json'),selection)
    mutations=mutation_checks(certs,models,reference) if run_mutations else None
    return {'schema':'SBC01-portable-replay-v1','record_id':'SBC01:portable-replay:v1','author':'Komorebi P.','status':'PASS','source_identity':'CONDITIONAL','new_oeis_labels':0,
        'manifest':manifest,'pinned_model_labels':len(models),'subset_models_checked':subset_count,'certificates_checked':len(certs),'mode_counts':modes,
        'exact_identity_assertion_events':identities,'raw_boundary_assertion_events':boundaries,'archive_bindings_checked':len(proofs),
        'unavailable':unavailable,'fresh_rejected_mutations':mutations,'node_executed':False,
        'scope':'Selected construction requests, including one zero self-pair; not a unique-formula, operator or nonself endpoint census. No source identity, coverage or semantic upgrade.'}

def optional_node(root,node_executable='node'):
    root=Path(root).resolve()
    def invoke(argv):
        try:
            result=subprocess.run(argv,cwd=root,capture_output=True,timeout=180)
        except (OSError,subprocess.TimeoutExpired) as error:
            raise ValueError('explicit Node replay unavailable: '+type(error).__name__) from None
        require(len(result.stdout)+len(result.stderr)<=1048576,'explicit Node log cap')
        require(result.returncode==0,'explicit Node replay did not reproduce the selected scope; inspect Node availability or engineering limits')
        return {'returncode':0,'stdout_sha256':sha(result.stdout),'stderr_sha256':sha(result.stderr)}
    suites=sorted((root/'tests').glob('test_constructor_*.mjs'))
    require(len(suites)>=2,'Node unit suites missing')
    unit=invoke([node_executable,'--test',*[str(p) for p in suites]])
    with tempfile.TemporaryDirectory(prefix='sbc01-replay-') as folder:
        output=Path(folder)/'javascript.json'
        pilot_run=invoke([node_executable,str(root/'src/browser_pilot.mjs'),'--pairs',str(root/'data/pilot-pairs.json'),'--models',str(root/'data/pilot-models.json'),'--output',str(output)])
        actual=read_json(output)
    require(actual['status']=='PASS' and (actual['requests'],actual['constructed'],actual['unavailable'])==(24,17,7),'explicit Node pilot outcome')
    models=checker.read_models(root/'inputs/rational-models.jsonl.gz');reference=checker.load_reference();checked=0
    for row in actual['rows']:
        require(row['expected_matched'] is True,'explicit Node request mismatch')
        if row['result']['status']=='constructed':
            proof=checker.verify_certificate(row['result']['certificate'],models,reference)
            require(proof['valid'] and proof['archived_bindings'],'explicit Node output certificate failed Python check');checked+=1
    require(checked==17,'explicit Node output certificate count')
    return {'node_unit_suites':len(suites),'unit_run':unit,'pilot_run':pilot_run,'requests':24,'constructed':17,'unavailable':7,'python_rechecks':checked,'Node':actual['node'],'sympy_used':False}

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--node',action='store_true',help='explicitly run Node unit tests and JavaScript archive pilot')
    parser.add_argument('--node-executable',default='node',help='executable used only with --node')
    parser.add_argument('--output',type=Path,help='optional new JSON result outside a sealed packet')
    args=parser.parse_args()
    try:
        if args.output:
            require(not args.output.exists(),'preserve existing replay output')
            require(not (ROOT/'MANIFEST_SHA256.json').is_file() or not args.output.resolve().is_relative_to(ROOT.resolve()),'sealed packet: replay output must be outside packet root')
        result=default_replay()
        if args.node:
            result['node']=optional_node(ROOT,args.node_executable);result['node_executed']=True
        if args.output:
            args.output.parent.mkdir(parents=True,exist_ok=True)
            with args.output.open('x',encoding='utf-8') as stream:stream.write(json.dumps(result,indent=2)+'\n')
    except (ValueError,KeyError,TypeError,ArithmeticError) as error:
        print(json.dumps({'status':'FAIL','reason':str(error),'source_identity':'CONDITIONAL'}));raise SystemExit(1)
    except OSError:
        print(json.dumps({'status':'FAIL','reason':'a required local replay file could not be read or written','source_identity':'CONDITIONAL'}));raise SystemExit(1)
    print(json.dumps(result,sort_keys=True))

if __name__=='__main__':
    main()
