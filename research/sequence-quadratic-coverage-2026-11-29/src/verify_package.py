import hashlib,json,pathlib
D=pathlib.Path(__file__).resolve().parents[1]
def main():
    entries=json.loads((D/'MANIFEST_SHA256.json').read_bytes())['files']
    for e in entries:
        p=(D/e['path']).resolve();assert p.is_relative_to(D.resolve()) and p.is_file();raw=p.read_bytes();assert len(raw)==e['size_bytes'] and hashlib.sha256(raw).hexdigest()==e['sha256'],e['path']
    print(json.dumps({'status':'PASS','payload_files':len(entries),'scope':'Byte integrity, not theorem verification'}))
if __name__=='__main__':main()
