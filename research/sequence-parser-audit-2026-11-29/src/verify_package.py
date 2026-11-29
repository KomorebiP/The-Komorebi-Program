"""Verify the compact payload manifest; this is not theorem verification."""
import hashlib,json
from pathlib import Path
D=Path(__file__).resolve().parents[1]
rows=json.loads((D/'MANIFEST_SHA256.json').read_bytes())['files']
assert len({r['path'] for r in rows})==len(rows)
for row in rows:
    p=(D/row['path']).resolve()
    assert p.is_relative_to(D.resolve()) and p.is_file(),row['path']
    raw=p.read_bytes();assert len(raw)==row['size_bytes'] and hashlib.sha256(raw).hexdigest()==row['sha256'],row['path']
print(json.dumps(dict(status='PASS',manifest_payloads=len(rows),scope='Exact payload bytes; mathematical assertions require their separate audit')))
