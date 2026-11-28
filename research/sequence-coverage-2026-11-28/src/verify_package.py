"""Verify the sealed payload inventory; does not execute commands from metadata."""
import pathlib,json,hashlib
def main():
    D=pathlib.Path(__file__).resolve().parents[1];m=json.loads((D/'MANIFEST_SHA256.json').read_text());count=0
    for row in m['files']:
        p=(D/row['path']).resolve();assert p.is_relative_to(D) and p.is_file(),row['path'];h=hashlib.sha256()
        with p.open('rb') as f:
            for b in iter(lambda:f.read(65536),b''):h.update(b)
        assert p.stat().st_size==row['size_bytes'] and h.hexdigest()==row['sha256'],row['path'];count+=1
    print(json.dumps({'status':'PASS','payload_files':count,'scope':'packaged byte integrity, not theorem verification'}))
if __name__=='__main__':main()
