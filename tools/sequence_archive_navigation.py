"""Seal and expose the bounded archive-navigation audit. Komorebi P."""
from pathlib import Path
import hashlib,html,json,zipfile
EDITION='research/sequence-archive-navigation-2026-11-30'
ARCHIVE='downloads/komorebi-sequence-archive-navigation-san01.zip'
def build(site):
    folder=site.root/EDITION
    if not folder.is_dir():return ''
    manifest=(folder/'MANIFEST_SHA256.json').read_bytes();rows=json.loads(manifest)['files']
    assert {p.relative_to(folder).as_posix() for p in folder.rglob('*') if p.is_file()}=={r['path'] for r in rows}|{'MANIFEST_SHA256.json'}
    for row in rows:
        path=(folder/row['path']).resolve();assert path.is_relative_to(folder.resolve())
        raw=path.read_bytes();assert len(raw)==row['size_bytes'] and hashlib.sha256(raw).hexdigest()==row['sha256']
    target=site.output/ARCHIVE;target.parent.mkdir(parents=True,exist_ok=True)
    with zipfile.ZipFile(target,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for path in sorted((p for p in folder.rglob('*') if p.is_file()),key=lambda p:p.relative_to(folder).as_posix()):
            info=zipfile.ZipInfo(path.relative_to(folder).as_posix(),date_time=(2026,11,30,0,0,0));info.create_system=3;info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o100644<<16;z.writestr(info,path.read_bytes())
    packed=target.read_bytes();meta={'record_id':'SAN-01:archive','url':ARCHIVE,'bytes':len(packed),'sha256':hashlib.sha256(packed).hexdigest(),'members':len(rows)+1,'evidence':'COMPUTATIONAL finite source-query and interface checks; zero new coverage','runtime_correction':'SAN-01A: maintained search starts its cancellable worker before loading the source manifest. The frozen ZIP preserves the preceding local source snapshot; its preflight wait is outside the worker time limit.'}
    site.write('sequence-archive-text/navigation-audit.json',json.dumps(meta));site.write('sequence-archive-text/navigation-source-manifest.json',manifest.decode())
    return '<p><a download href="'+ARCHIVE+'">SAN-01 search, physical-line navigation and query audit (ZIP)</a> · <a href="sequence-archive-text/navigation-audit.json">Packet SHA-256 and scope</a></p>'
