"""Bounded synthetic compressed-delivery preview. Author: Komorebi P.

The all-zero revision is a test fixture, not a source/deployment assertion.
Raw indexed JSON routes intentionally return HTML to expose test clients
that bypass the real in-page authenticated reader loader.
"""
from functools import partial
from hashlib import sha256
from http.server import SimpleHTTPRequestHandler,ThreadingHTTPServer
from pathlib import Path
from urllib.parse import unquote,urlsplit
import argparse,gzip,json
from reader_delivery import compressed_json


def serve(root,port,packaged=False):
    root=Path(root).resolve();assert root.is_dir();cache={};records={}
    if packaged:
        files=[p for p in root.rglob('*.json') if p.is_file() and compressed_json(p.relative_to(root).as_posix())]
        if sum(p.stat().st_size for p in files)>512*1024*1024 or any(p.stat().st_size>128*1024*1024 for p in files):raise ValueError('Preview fixture input cap exceeded')
        for p in files:
            name=p.relative_to(root).as_posix();raw=p.read_bytes();packed=gzip.compress(raw,compresslevel=9,mtime=0);cache[name+'.gz']=packed
            records[name]={'gzip':name+'.gz','bytes':len(raw),'gzip_bytes':len(packed),'sha256':sha256(raw).hexdigest(),'gzip_sha256':sha256(packed).hexdigest()}
        assert 'assets/sequence-library-data.json' in records
    manifest=json.dumps({'schema':1,'revision':'0'*40,'fixture':True,'files':records},separators=(',',':')).encode('utf-8')
    class Handler(SimpleHTTPRequestHandler):
        def log_message(self,*args):pass
        def send(self,raw,content_type):
            self.send_response(200);self.send_header('Content-Type',content_type);self.send_header('Content-Length',str(len(raw)));self.end_headers();self.wfile.write(raw)
        def do_GET(self):
            name=unquote(urlsplit(self.path).path).lstrip('/');path=(root/name).resolve()
            if not path.is_relative_to(root):self.send_error(400);return
            if packaged:
                if name=='delivery.json':self.send(manifest,'application/json');return
                if name in records:self.send(b'<!doctype html><title>Raw export fixture</title><p>Use authenticated reader delivery.</p>','text/html');return
                if name in cache:self.send(cache[name],'application/gzip');return
                if path.is_file() and path.suffix=='.html':
                    raw=path.read_bytes()
                    if b'reader-data.js' not in raw:
                        depth=len(Path(name).parts)-1;script=('../'*depth+'assets/reader-data.js').encode('ascii');raw=raw.replace(b'<head>',b'<head><script src="'+script+b'"></script>',1)
                    self.send(raw,'text/html; charset=utf-8');return
            return super().do_GET()
    print(json.dumps({'url':f'http://127.0.0.1:{port}/','synthetic_packaged_fixture':packaged,'compressed_indexes':len(records)}),flush=True)
    ThreadingHTTPServer(('127.0.0.1',port),partial(Handler,directory=str(root))).serve_forever()


if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--root',type=Path,required=True);parser.add_argument('--port',type=int,required=True);parser.add_argument('--packaged',action='store_true');args=parser.parse_args();serve(args.root,args.port,args.packaged)
