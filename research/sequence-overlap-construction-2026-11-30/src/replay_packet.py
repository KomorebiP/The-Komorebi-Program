"""Portable stdlib-only independent replay. Never edits the input packet."""
import argparse,gzip,hashlib,json
from pathlib import Path
from overlap import load,calculate,MODEL_SHA
from check_overlap import check
from check_operator import verify
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--output',type=Path);a=ap.parse_args();root=Path(__file__).resolve().parents[1]
    manifest=json.loads((root/'MANIFEST_SHA256.json').read_bytes())
    listed={r['path'] for r in manifest['files']};actual={p.relative_to(root).as_posix() for p in root.rglob('*') if p.is_file() and '__pycache__' not in p.parts and p.suffix!='.pyc'}
    assert listed|{'MANIFEST_SHA256.json'}==actual
    for row in manifest['files']:
        raw=(root/row['path']).read_bytes();assert len(raw)==row['size_bytes'] and hashlib.sha256(raw).hexdigest()==row['sha256']
    expected=json.loads((root/'data/scope-overlaps.json').read_bytes());fresh=calculate(*load(root/'inputs'))
    for key in ['rational','moduli','cohort']:assert fresh[key]==expected[key]
    counts=check(root/'inputs',expected)
    raw=(root/'inputs/rational-models.jsonl.gz').read_bytes();assert hashlib.sha256(raw).hexdigest()==MODEL_SHA
    models={m['id']:m for m in map(json.loads,gzip.decompress(raw).splitlines())};certificates=[]
    for path in sorted((root/'data/certificates').glob('*.json')):certificates.append(verify(json.loads(path.read_bytes()),models))
    result=dict(status='PASS',author='Komorebi P.',overlaps=counts,operators=len(certificates),operator_identities=sum(r['exact_operator_identities'] for r in certificates),source_identity='CONDITIONAL')
    if a.output:a.output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result))
if __name__=='__main__':main()
