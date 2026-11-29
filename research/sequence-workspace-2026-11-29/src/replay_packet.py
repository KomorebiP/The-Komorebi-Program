"""Verify a sealed UWS-01 packet without the original workspace. Komorebi P."""
import argparse,gzip,hashlib,json,pathlib,tempfile
from verify_lane_index import verify as lanes
from verify_modular_index import verify as modular
P=pathlib.Path(__file__).resolve().parents[1]
def main():
 p=argparse.ArgumentParser();p.add_argument('--output',type=pathlib.Path,required=True);a=p.parse_args()
 for pin in json.loads((P/'MANIFEST_SHA256.json').read_bytes())['files']:
  target=(P/pin['path']).resolve();assert target.is_relative_to(P.resolve())
  raw=target.read_bytes();assert len(raw)==pin['size_bytes'] and hashlib.sha256(raw).hexdigest()==pin['sha256'],pin['path']
 rows=sorted(map(json.loads,gzip.decompress((P/'inputs/rational-models.jsonl.gz').read_bytes()).splitlines()),key=lambda r:r['id'])
 with tempfile.TemporaryDirectory() as temp:
  audit=pathlib.Path(temp)/'audit.json';audit.write_bytes(gzip.decompress((P/'data/lane-index-audit.json.gz').read_bytes()))
  l=lanes(P/'inputs/rational-models.jsonl.gz',P/'data/lane-index.json',audit)
 m=modular(json.loads((P/'data/modular-membership-index.json').read_bytes()),json.loads((P/'data/modular-membership-audit.json').read_bytes()),rows,json.loads((P/'inputs/inventory.json').read_bytes()))
 names=json.loads((P/'data/rational-names.json').read_bytes());bindings=list(map(json.loads,gzip.decompress((P/'data/name-bindings.jsonl.gz').read_bytes()).splitlines()))
 assert [r[0] for r in names['names']]==[r['id'] for r in rows]==[r['id'] for r in bindings]
 for (rid,name),binding,model in zip(names['names'],bindings,rows,strict=True):
  assert binding['offset']==model['offset'] and binding['name_sha256']==hashlib.sha256(name.encode()).hexdigest()
 report=dict(status='PASS',author='Komorebi P.',lane=l,modular=m,name_receipts=len(bindings),source_identity='CONDITIONAL',name_scope='Included row receipt hashes; reproducing the database join requires the separately pinned recovered Stage22 database')
 a.output.parent.mkdir(parents=True,exist_ok=True);a.output.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8');print(json.dumps(report))
if __name__=='__main__':main()
