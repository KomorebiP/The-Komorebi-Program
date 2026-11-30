"""Read literal source lines offline; no expressions are evaluated. Komorebi P."""
import argparse,gzip,hashlib,json,re
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('query');p.add_argument('--limit',type=int,default=50);a=p.parse_args()
root=Path(__file__).resolve().parents[1];folder=root/'data/archive-v2'
if not folder.exists():folder=root/'data/archive'
m=json.loads((folder/'manifest.json').read_bytes());label=re.fullmatch(r'[Aa]?(\d{1,6})',a.query.strip());n=int(label[1]) if label else None;shown=total=0
if not 1<=a.limit<=1000:raise SystemExit('Choose --limit 1..1000')
for s in m['shards']:
 if n is not None and s['bucket']!=n//10000:continue
 packed=(folder/s['path']).read_bytes();assert len(packed)==s['gzip_bytes'] and hashlib.sha256(packed).hexdigest()==s['gzip_sha256'];raw=gzip.decompress(packed);assert len(raw)==s['bytes'] and hashlib.sha256(raw).hexdigest()==s['sha256']
 for r in json.loads(raw)['records']:
  if n is not None and r['id']!=n:continue
  for f in r['formulas']:
   if n is not None or all(w in (r['name']+' '+f['body']).lower() for w in a.query.lower().split()):
    total+=1
    if shown<a.limit:print(json.dumps({'id':'A%06d'%r['id'],'name':r['name'],'offset_first':r['offset_first'],'offset_second':r['offset_second'],**f},ensure_ascii=False));shown+=1
print(json.dumps({'matching_literal_lines':total,'shown':shown,'source_identity':'CONDITIONAL','scope':'Literal archived text; parser success is not proof.'}))
