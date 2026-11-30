"""Portable SRB verification; standard library, no writes/network. Komorebi P."""
import argparse,hashlib,json
from pathlib import Path,PurePosixPath
import audit_benchmark as audit
ROOT=Path(__file__).resolve().parents[1]
def check_packet(root):
 path=root/'MANIFEST_SHA256.json'
 if not path.exists():return dict(status='unsealed working directory',files=0)
 manifest=json.loads(path.read_bytes());expected={};actual={}
 for row in manifest['files']:
  name=row['path'];p=PurePosixPath(name)
  if p.is_absolute() or '..' in p.parts or str(p)!=name or name in expected or name=='MANIFEST_SHA256.json':raise ValueError('unsafe/duplicate manifest path')
  expected[name]=row
 for p in root.rglob('*'):
  if '__pycache__' in p.parts or p.suffix=='.pyc':continue
  if p.is_symlink():raise ValueError('symlink in packet')
  if p.is_file() and p.name!='MANIFEST_SHA256.json':actual[p.relative_to(root).as_posix()]=p
 if set(actual)!=set(expected):raise ValueError('packet member set changed')
 for name,p in actual.items():
  data=p.read_bytes();row=expected[name]
  if len(data)!=row['size_bytes'] or hashlib.sha256(data).hexdigest()!=row['sha256']:raise ValueError('packet hash changed: '+name)
 return dict(status='PASS',files=len(actual),manifest_sha256=hashlib.sha256(path.read_bytes()).hexdigest())
def replay(root):
 root=Path(root).resolve();packet=check_packet(root);report=audit.audit(root)
 run=audit.check_manifest(root,root/'results/forced-audit-v1/manifest.json')
 stored=json.loads((root/'results/forced-audit-v1/table.json').read_bytes())
 for field in ['independent_word_decisions','main_bundles_roundtripped','main_cost_partitions_checked','comparison_rows','independent_greedy_or_literal_regenerations','forced_calibration_advance_bundles','matched_tasks','negative_excess_decompositions']:
  if report[field]!=stored[field]:raise ValueError('replay differs from observed audit: '+field)
 forced=(root/'results/forced-audit-v1/forced-advance-bundle.json').read_bytes()
 if hashlib.sha256(forced).hexdigest()!=stored['forced_bundle_sha256']:raise ValueError('forced control artifact changed')
 return dict(schema='SRB01-portable-replay-v1',record_id='SRB01:portable-replay:v1',author='Komorebi P.',status='PASS',packet=packet,baseline_run=report['baseline_manifest'],forced_run=run,raw_models=report['raw_models_authenticated'],word_decisions=report['independent_word_decisions'],main_bundle_roundtrips=report['main_bundles_roundtripped'],cost_partitions=report['main_cost_partitions_checked'],greedy_or_literal_regenerations=report['independent_greedy_or_literal_regenerations'],forced_calibration_advance_bundles=report['forced_calibration_advance_bundles'],matched_tasks=report['matched_tasks'],heldout_excess_bytes=22524,new_oeis_labels=0,source_identity='CONDITIONAL',scope='Only the selected fixed-model tasks, frozen eight-word bank and stated raw JSON codec. No general compression, impossibility, novelty or source-identity upgrade.')
if __name__=='__main__':
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--root',type=Path,default=ROOT);args=parser.parse_args();print(json.dumps(replay(args.root),sort_keys=True))
