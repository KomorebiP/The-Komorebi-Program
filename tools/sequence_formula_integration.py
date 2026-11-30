"""SRD-02 source parsing/library integration audit delivery. Komorebi P."""
import hashlib,json,zipfile
EDITION='research/sequence-formula-integration-2026-11-30'
ARCHIVE='downloads/komorebi-sequence-formula-integration-srd02.zip'
def build(site):
    folder=site.root/EDITION
    manifest=(folder/'MANIFEST_SHA256.json').read_bytes();rows=json.loads(manifest)['files']
    if {p.relative_to(folder).as_posix() for p in folder.rglob('*') if p.is_file()}!={r['path'] for r in rows}|{'MANIFEST_SHA256.json'}:raise ValueError('SRD-02 member set changed')
    for row in rows:
        path=(folder/row['path']).resolve()
        if not path.is_relative_to(folder.resolve()):raise ValueError('SRD-02 unsafe source path')
        raw=path.read_bytes()
        if len(raw)!=row['size_bytes'] or hashlib.sha256(raw).hexdigest()!=row['sha256']:raise ValueError('SRD-02 source changed: '+row['path'])
    target=site.output/ARCHIVE;target.parent.mkdir(parents=True,exist_ok=True)
    with zipfile.ZipFile(target,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        # The sealed Windows packet used case-insensitive path ordering. Make
        # that order explicit so Linux reproduces the same ZIP bytes.
        for path in sorted((p for p in folder.rglob('*') if p.is_file()),key=lambda p:p.relative_to(folder).as_posix().casefold()):
            info=zipfile.ZipInfo(path.relative_to(folder).as_posix(),date_time=(2026,11,30,0,0,0));info.create_system=3;info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o100644<<16;z.writestr(info,path.read_bytes())
    raw=target.read_bytes();meta=dict(record_id='SRD-02:archive',url=ARCHIVE,sha256=hashlib.sha256(raw).hexdigest(),bytes=len(raw),members=len(rows)+1,evidence='COMPUTATIONAL source-partition and parser checks; preserved CONDITIONAL model identities',new_oeis_labels=0)
    meta['runtime_refinement']='Saved formula queries rerun with stale-response protection; selections retain the Formulas view; previews preserve GF labels/variables and post-citation conditions; portable ZIP ordering is explicit. The sealed initial packet remains unchanged.'
    meta['runtime_sources']={name:hashlib.sha256((site.root/'website/assets'/name).read_bytes()).hexdigest() for name in ['sequence-formula-library-ui.mjs','sequence-access-ui.mjs','sequence-formula-blocks.mjs','sequence-archive-inspector.mjs','math-display.mjs']}
    site.write('sequence-formula-integration/archive.json',json.dumps(meta));site.write('sequence-formula-integration/source-manifest.json',manifest.decode())
    from sequence_hub import render_source
    body='<div class="sequence-hub"><h1>Formula library integration and connected-source parsing</h1><p><a href="../sequence-library.html#sequence-formulas">Open formulas</a> · <a download href="../'+ARCHIVE+'">Download SRD-02</a> · <a href="archive.json">ZIP hash and scope</a></p>'
    body+='<p>The downloadable ZIP preserves the initial audit snapshot. Current runtime refinements retain saved-query results and the Formulas view, preserve generating-function labels and variables, and keep conditions after author/date citations visible. The archive metadata identifies the current runtime source hashes. The sealed ZIP is unchanged.</p>'
    for name in ['README.md','PROOFS.md','GAPS.md']:body+=render_source((folder/name).read_text(encoding='utf8'))
    site.page('sequence-formula-integration/proofs.html','Formula integration and source parsing audit',body+'</div>')
    return '<p><a href="sequence-formula-integration/proofs.html">Library-first search and connected-source parsing audit</a> · <a download href="'+ARCHIVE+'">SRD-02 audit packet</a> · <a href="sequence-formula-integration/archive.json">SHA-256 and scope</a></p>'
