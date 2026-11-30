"""Frozen SRD-01 reading/source-preservation audit, separate from predecessor packets."""
import hashlib,html,json,zipfile
EDITION='research/sequence-reading-2026-11-30'
ARCHIVE='downloads/komorebi-sequence-reading-srd01.zip'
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
    raw=target.read_bytes();meta=dict(record_id='SRD-01:archive',url=ARCHIVE,sha256=hashlib.sha256(raw).hexdigest(),bytes=len(raw),members=len(rows)+1,evidence='COMPUTATIONAL source-preservation and focused browser checks; CONDITIONAL OEIS identities',new_oeis_labels=0,runtime_refinement='Focusable source scroll regions, independent saved queries, explicit tools label and enlarged-phone control layout; initial accepted snapshot preserved in the ZIP',runtime_stylesheet_sha256=hashlib.sha256((site.root/'website/assets/sequence-workspace.css').read_bytes()).hexdigest(),runtime_source_sha256=hashlib.sha256((site.root/'website/assets/sequence-archive-inspector.mjs').read_bytes()).hexdigest())
    site.write('sequence-reading/archive.json',json.dumps(meta));site.write('sequence-reading/source-manifest.json',manifest.decode())
    from sequence_hub import render_source
    body='<div class="sequence-hub"><h1>Sequence reading and source-preservation checks</h1><p><a href="../sequence-library.html#sequence-formulas">Open sequence reading</a> · <a download href="../'+ARCHIVE+'">Download SRD-01</a> · <a href="archive.json">ZIP hash and scope</a></p>'
    for name in ['PROOFS.md','GAPS.md','README.md']:body+=render_source((folder/name).read_text(encoding='utf8'))
    site.page('sequence-reading/proofs.html','Sequence reading audit',body+'</div>')
    return '<p><a href="sequence-reading/proofs.html">Reading structure and source-preservation checks</a> · <a download href="'+ARCHIVE+'">SRD-01 portable reading/source-preservation audit (ZIP)</a> · <a href="sequence-reading/archive.json">SHA-256 and scope</a></p>'
