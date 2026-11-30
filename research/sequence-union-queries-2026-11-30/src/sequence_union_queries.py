"""Frozen SUQ-01 query/certificate audit, separate from predecessor packets."""
import hashlib,html,json,zipfile
EDITION='research/sequence-union-queries-2026-11-30'
ARCHIVE='downloads/komorebi-sequence-union-queries-suq01.zip'
def build(site):
    folder=site.root/EDITION
    if not folder.is_dir():return ''
    manifest=(folder/'MANIFEST_SHA256.json').read_bytes();rows=json.loads(manifest)['files']
    assert {p.relative_to(folder).as_posix() for p in folder.rglob('*') if p.is_file()}=={r['path'] for r in rows}|{'MANIFEST_SHA256.json'}
    for row in rows:
        p=(folder/row['path']).resolve();assert p.is_relative_to(folder.resolve());raw=p.read_bytes();assert len(raw)==row['size_bytes'] and hashlib.sha256(raw).hexdigest()==row['sha256']
    target=site.output/ARCHIVE;target.parent.mkdir(parents=True,exist_ok=True)
    with zipfile.ZipFile(target,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for p in sorted((p for p in folder.rglob('*') if p.is_file()),key=lambda p:p.relative_to(folder).as_posix()):
            info=zipfile.ZipInfo(p.relative_to(folder).as_posix(),date_time=(2026,11,30,0,0,0));info.create_system=3;info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o100644<<16;z.writestr(info,p.read_bytes())
    raw=target.read_bytes();meta=dict(record_id='SUQ-01:archive',url=ARCHIVE,sha256=hashlib.sha256(raw).hexdigest(),bytes=len(raw),members=len(rows)+1,evidence='EXACT inherited predicate contracts and component soundness; COMPUTATIONAL declared finite query checks; CONDITIONAL OEIS source binding',new_oeis_labels=0)
    site.write('sequence-union-queries/archive.json',json.dumps(meta));site.write('sequence-union-queries/source-manifest.json',manifest.decode())
    from sequence_hub import render_source
    body='<div class="sequence-hub"><h1>Typed endpoint-union query contracts and audit</h1><p><a href="../sequence-library.html#suq01-unions">Open union queries</a> · <a download href="../'+ARCHIVE+'">Download SUQ-01</a> · <a href="archive.json">ZIP hash and scope</a></p>'
    for name in ['PROOFS.md','GAPS.md','README.md']:body+=render_source((folder/name).read_text(encoding='utf8'))
    site.page('sequence-union-queries/proofs.html','Typed endpoint-union query audit',body+'</div>')
    return '<p><a href="sequence-union-queries/proofs.html">Query contracts and finite checks</a> · <a download href="'+ARCHIVE+'">SUQ-01 portable query/certificate audit (ZIP)</a> · <a href="sequence-union-queries/archive.json">SHA-256 and scope</a></p>'
