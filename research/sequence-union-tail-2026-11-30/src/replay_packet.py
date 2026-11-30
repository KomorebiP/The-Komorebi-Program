"""SUT-01 standard-library replay; keep sealed packet members unchanged."""
import argparse,hashlib,json
from pathlib import Path
from union import load,calculate
from check_union import check
from check_tail import read_models,verify
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--output',type=Path);a=ap.parse_args();root=Path(__file__).resolve().parents[1]
    if a.output and a.output.resolve().is_relative_to(root):raise ValueError('Write replay reports outside the sealed packet directory')
    if a.output and a.output.exists():raise ValueError('Preserve previous reports; choose a new output path')
    manifest=json.loads((root/'MANIFEST_SHA256.json').read_bytes());listed={row['path'] for row in manifest['files']}
    actual={p.relative_to(root).as_posix() for p in root.rglob('*') if p.is_file() and '__pycache__' not in p.parts and p.suffix!='.pyc'}
    assert listed|{'MANIFEST_SHA256.json'}==actual
    for row in manifest['files']:
        raw=(root/row['path']).read_bytes();assert len(raw)==row['size_bytes'] and hashlib.sha256(raw).hexdigest()==row['sha256']
    expected=json.loads((root/'data/global-counts.json').read_bytes());fresh=calculate(*load(root/'inputs'))
    for k in ['cohort','moduli','basis_primes','rational','modular_union','intersections','outside','typed_unions','per_modulus','examples']:assert fresh[k]==expected[k]
    independent=check(root/'inputs',expected);models=read_models(root/'inputs/rational-models.jsonl.gz')
    certificates=[verify(json.loads(p.read_bytes()),models) for p in sorted((root/'data/certificates').glob('*.json'))]
    assert certificates and all(c['archived_bindings'] for c in certificates)
    result=dict(status='PASS',author='Komorebi P.',modular_union=expected['modular_union'],typed_unions=expected['typed_unions'],independent_union_status=independent['status'],moduli=16,model_labels=41013,tail_certificates=len(certificates),exact_residual_identities=sum(c['exact_residual_identities'] for c in certificates),raw_boundary_values_checked=sum(c['raw_boundary_values_checked'] for c in certificates),source_identity='CONDITIONAL',new_oeis_labels=0)
    if a.output:
        a.output.parent.mkdir(parents=True,exist_ok=True)
        with a.output.open('x',encoding='utf-8') as f:f.write(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result))
if __name__=='__main__':main()
