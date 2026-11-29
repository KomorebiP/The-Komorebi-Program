"""Archived display names, separate from rational-model source binding."""
import argparse,gzip,hashlib,io,json,pathlib,sqlite3
R=pathlib.Path(__file__).resolve().parents[3]
MODELS=R/'publication/research/sequence-federation-2026-11-28/inputs/rational-models.jsonl.gz'
DATABASE=R/'workspaces/Komorebi_Stage22_Recovered/research/sequence-proof-stage22/data/oeis_formula_catalogue.sqlite'
SHA='90a2d5253b0a4e7992675b3959fc1c7c7a4e8bec4f995facd94cb0487859a532'
def digest(raw):return hashlib.sha256(raw).hexdigest()
def main():
    p=argparse.ArgumentParser();p.add_argument('--out',required=True,type=pathlib.Path);a=p.parse_args();a.out.mkdir(parents=True,exist_ok=True)
    before=digest(DATABASE.read_bytes());assert before==SHA
    models=[json.loads(line) for line in gzip.decompress(MODELS.read_bytes()).splitlines()];assert len(models)==41013
    database=sqlite3.connect(DATABASE.resolve().as_uri()+'?mode=ro',uri=True)
    names=[];bindings=[]
    for model in models:
        name,offset,source_sha=database.execute('select name,offset_first,sha256 from sequence where id=?',(model['id'],)).fetchone()
        assert isinstance(name,str) and name.strip() and offset==model['offset']
        names.append([model['id'],name])
        bindings.append(dict(record_id='UWS-01:NAME:A%06d'%model['id'],id=model['id'],offset=offset,source_sha256=source_sha,name_sha256=digest(name.encode())))
    database.close();assert digest(DATABASE.read_bytes())==before
    source=dict(authority='Pinned recovered Stage22 catalogue',database_sha256=SHA,models_sha256=digest(MODELS.read_bytes()),source_identity='CONDITIONAL',scope='Display-name metadata joined by archived label and matching offset; not a new P/Q source-identity proof',license='CC-BY-SA-4.0; OEIS Foundation Inc.')
    (a.out/'rational-names.json').write_text(json.dumps(dict(schema=1,source=source,names=names),ensure_ascii=False,separators=(',',':'))+'\n',encoding='utf-8')
    raw=b''.join((json.dumps(row,sort_keys=True,separators=(',',':'))+'\n').encode() for row in bindings)
    with (a.out/'name-bindings.jsonl.gz').open('wb') as file:
        with gzip.GzipFile(filename='',fileobj=file,mode='wb',compresslevel=9,mtime=0) as gz:gz.write(raw)
    report=dict(author='Komorebi P.',checkpoint='UWS-01-name-metadata',status='PASS',records=len(names),offset_matches=len(names),source=source,bytes=(a.out/'rational-names.json').stat().st_size,sha256=digest((a.out/'rational-names.json').read_bytes()))
    (a.out/'name-audit.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8');print(json.dumps(report))
if __name__=='__main__':main()
