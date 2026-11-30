"""Independent complete source/reader comparison, stdlib, read-only SQLite."""
import argparse,gzip,hashlib,json,sqlite3
from pathlib import Path

# Keep the dated formula and source credit link. Withhold selected personal bylines.
_WITHHELD = {'32:263': 'c008ebc9d7b83705f5e56daebfbc0fd3128a17dda472b55418ba658627edafde', '45:657': 'b1824a11c7be02d7cc3bb7a83fca7a2495cd8780da8180d79f93d71a6c3ab194', '73:153': '7d037b9a6ae33b600b42b668f717b02794a6002ff6ae31ad1277c655a6d76290', '78:101': '7c86c8a3d88a0c4eec698477aee34e89f1cd6bb9b5b719e668a1ba730a0ed3c8', '931:191': 'b860f7c1536689e38e40b66011d8b5347ac174cb04908aa14b347e6445fe8378', '1045:384': 'cecf5599c7068e35e3933394ca5af0e8de3586ea07a211184fd9b99d9ffe88e6', '1076:101': '721b33ad33dbfd91b2fbd8906db60e6e3fac7fa44ba84b5976b5e3e9150f4a43', '1077:56': 'f33260e8eb570f28bb0e25a04eda82503fd61b0bdb10a4bead1052bc5388d5af', '1333:219': '7592589d994ca6cf9d4ce66d136c10e8f83bbd5fa12e74e2c02ffba57c2aaa7c', '1591:59': '29610ded3ceb2c13163d962afaa88a4d862999fd4715debb5bb5e82b906708b7', '14551:106': '9db8d96a1bd3e564984ec551a93dc038312761b00c07375a503591c981632eca', '34943:44': '160646d0e3411cf099cf006ac7bf1ffd922e560ac721a273f423671aebd5d393', '163865:13': '9d70251250643100046caaf1f5f5ab6692e0cf3737c8fe928770ee20f0a3df37'}
def publish_line(identifier,line,body):
    import hashlib, re
    pin=_WITHHELD.get(str(identifier)+":"+str(line))
    if pin is None:return body
    if hashlib.sha256(body.encode()).hexdigest()!=pin:raise ValueError("Source line changed")
    text,count=re.subn(r"_[^_]+_, (?=[A-Z][a-z]{2} [0-9]{2} [0-9]{4})","_author withheld_, ",body,count=1)
    if count!=1:raise ValueError("Unrecognized attribution")
    return text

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
   got=(record['id'],record['name'],record['offset_first'],record['offset_second'],record['parse_status'],f['line'],f['body'],f['notation_mask']);s=next(source);want=(s[0],s[1],str(s[2]) if s[2] is not None else None,str(s[3]) if s[3] is not None else None,*s[4:]);want=(*want[:6],publish_line(want[0],want[5],want[6]),want[7]);assert got==want;lines+=1
  if record['id'] in (45,59095,202955):fixtures[str(record['id'])]=[record['offset_first'],record['offset_second']]
 assert source.fetchone() is None
assert labels==193545 and lines==547653 and fixtures['202955']==['666262452970848504','1'] and fixtures['59095']==['1',None]
a.output.parent.mkdir(parents=True,exist_ok=True);a.output.write_text(json.dumps({'status':'PASS','labels':labels,'literal_lines':lines,'shards':41,'database_sha256':expected,'fixtures':fixtures,'evidence':'COMPUTATIONAL complete source projection comparison; not formula validity'},indent=2)+'\n',encoding='utf8');print(a.output.read_text())
