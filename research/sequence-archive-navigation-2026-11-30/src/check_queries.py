"""Independent read-only SQLite filter comparison; no reader predicate import."""
from pathlib import Path
import argparse,hashlib,json,re,sqlite3,time
R=Path(__file__).resolve().parents[1]
p=argparse.ArgumentParser();p.add_argument('--reader',required=True);p.add_argument('--output',required=True);p.add_argument('--database',type=Path,default=R/'workspaces/Komorebi_Stage22_Recovered/research/sequence-proof-stage22/data/oeis_formula_catalogue.sqlite');a=p.parse_args()
db=a.database.resolve()
assert hashlib.sha256(db.read_bytes()).hexdigest()=='90a2d5253b0a4e7992675b3959fc1c7c7a4e8bec4f995facd94cb0487859a532'
reader=json.loads((R/a.reader).read_bytes());cases=[]
for c in reader['cases']:
    f=c['filters'];query=c['query'].strip();label=int(query.lstrip('aA')) if re.fullmatch(r'[Aa]?[0-9]{1,6}',query) else None
    cases.append((c,label,query.lower().split(),f.get('field','all'),f.get('notation'),f.get('bucket'),hashlib.sha256(),set(),[0]))
started=time.monotonic();con=sqlite3.connect(db.as_uri()+'?mode=ro',uri=True);con.execute('PRAGMA query_only=ON');con.set_progress_handler(lambda:int(time.monotonic()-started>120),100000)
count=0
for rid,line,body,mask,name in con.execute('SELECT f.id,f.line,f.body,f.notation_mask,s.name FROM formula f JOIN sequence s ON s.id=f.id ORDER BY f.id,f.line'):
    count+=1;name_l=name.lower();body_l=body.lower()
    for c,label,words,field,notation,bucket,h,labels,lines in cases:
        if label is not None and rid!=label or bucket is not None and rid//10000!=bucket or notation is not None and not(mask & (1<<notation)):continue
        text=name_l if field=='name' else body_l if field=='formula' else name_l+' '+body_l
        if label is None and not all(w in text for w in words):continue
        h.update(f'{rid},{line}\n'.encode());labels.add(rid);lines[0]+=1
    if count%10000==0 and time.monotonic()-started>120:raise TimeoutError('SQLite comparison cap')
con.close();assert count==547653
verified=[]
for c,_,_,_,_,_,h,labels,lines in cases:
    assert (c['lines'],c['labels'],c['ordered_keys_sha256'])==(lines[0],len(labels),h.hexdigest()),c['id']
    verified.append(dict(case_id=c['id'],lines=lines[0],labels=len(labels),ordered_keys_sha256=h.hexdigest()))
report=dict(record_id='SAN-01:independent-SQLite-query-comparison',status='PASS',source_database_sha256=reader['source_database_sha256'],source_lines=count,cases=verified,seconds=round(time.monotonic()-started,3),scope='All ordered query result keys compared for 38 declared lexical/name/body/range/identifier cases. No formula validity or new coverage claim.')
with (R/a.output).open('x',encoding='utf8') as out:json.dump(report,out,indent=2);out.write('\n')
print(json.dumps(dict(status='PASS',source_lines=count,cases=len(verified))))
