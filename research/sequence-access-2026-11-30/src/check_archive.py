"""Independent complete source/reader comparison, stdlib, read-only SQLite."""
import argparse,gzip,hashlib,json,sqlite3
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--database',type=Path,required=True);p.add_argument('--archive',type=Path,required=True);p.add_argument('--output',type=Path,required=True);a=p.parse_args()
expected='90a2d5253b0a4e7992675b3959fc1c7c7a4e8bec4f995facd94cb0487859a532'
assert hashlib.sha256(a.database.read_bytes()).hexdigest()==expected
db=sqlite3.connect(a.database.resolve().as_uri()+'?mode=ro',uri=True);db.execute('PRAGMA query_only=ON');manifest=json.loads((a.archive/'manifest.json').read_bytes());assert manifest['schema']=='sequence-archived-formulas-v2';labels=lines=0;fixtures={}
for shard in manifest['shards']:
 packed=(a.archive/shard['path']).read_bytes();assert len(packed)==shard['gzip_bytes'] and hashlib.sha256(packed).hexdigest()==shard['gzip_sha256'];raw=gzip.decompress(packed);assert len(raw)==shard['bytes'] and hashlib.sha256(raw).hexdigest()==shard['sha256']
 rows=json.loads(raw)['records'];source=db.execute('SELECT s.id,s.name,s.offset_first,s.offset_second,s.parse_status,f.line,f.body,f.notation_mask FROM sequence s JOIN formula f ON s.id=f.id WHERE s.id>=? AND s.id<? ORDER BY s.id,f.line',(shard['bucket']*10000,(shard['bucket']+1)*10000))
 for record in rows:
  labels+=1
  for f in record['formulas']:
   got=(record['id'],record['name'],record['offset_first'],record['offset_second'],record['parse_status'],f['line'],f['body'],f['notation_mask']);s=next(source);want=(s[0],s[1],str(s[2]) if s[2] is not None else None,str(s[3]) if s[3] is not None else None,*s[4:]);assert got==want;lines+=1
  if record['id'] in (45,59095,202955):fixtures[str(record['id'])]=[record['offset_first'],record['offset_second']]
 assert source.fetchone() is None
assert labels==193545 and lines==547653 and fixtures['202955']==['666262452970848504','1'] and fixtures['59095']==['1',None]
a.output.parent.mkdir(parents=True,exist_ok=True);a.output.write_text(json.dumps({'status':'PASS','labels':labels,'literal_lines':lines,'shards':41,'database_sha256':expected,'fixtures':fixtures,'evidence':'COMPUTATIONAL complete source projection comparison; not formula validity'},indent=2)+'\n',encoding='utf8');print(a.output.read_text())
