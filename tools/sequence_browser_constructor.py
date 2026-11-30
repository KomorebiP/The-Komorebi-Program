"""SBC-01 bounded construction, independent checks and selected-pair UI."""
import hashlib,json,zipfile
EDITION='research/sequence-browser-constructor-2026-11-30'
ARCHIVE='downloads/komorebi-sequence-browser-constructor-sbc01.zip'
MODULES=['sequence-constructor-core.mjs','sequence-constructor-checker.mjs','sequence-constructor-worker.mjs','sequence-constructor-ui.mjs']
def sha(raw):return hashlib.sha256(raw).hexdigest()
def build(site):
    folder=site.root/EDITION;manifest=json.loads((folder/'MANIFEST_SHA256.json').read_bytes())
    members={p.relative_to(folder).as_posix() for p in folder.rglob('*') if p.is_file() and '__pycache__' not in p.parts and p.suffix!='.pyc'}
    if {r['path'] for r in manifest['files']}|{'MANIFEST_SHA256.json'}!=members:raise ValueError('Browser constructor packet member set changed')
    for row in manifest['files']:
        raw=(folder/row['path']).read_bytes()
        if len(raw)!=row['size_bytes'] or sha(raw)!=row['sha256']:raise ValueError('Browser constructor packet changed: '+row['path'])
    target=site.output/ARCHIVE;target.parent.mkdir(parents=True,exist_ok=True)
    with zipfile.ZipFile(target,'w',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for name in sorted(members):
            info=zipfile.ZipInfo('Komorebi_Sequence_Browser_Constructor_SBC01/'+name,date_time=(2026,11,30,0,0,0));info.create_system=3;info.compress_type=zipfile.ZIP_DEFLATED;z.writestr(info,(folder/name).read_bytes())
    metadata=dict(edition='SBC-01',url=ARCHIVE,bytes=target.stat().st_size,sha256=sha(target.read_bytes()),source_identity='CONDITIONAL',new_oeis_labels=0,modes=['causal','full','tail'],input_degree_cap=16,polynomial_weight_cap=3,forward_shift_cap=3,tail_residual_degree_cap=4)
    site.write('sequence-constructor/archive.json',json.dumps(metadata));site.write('sequence-constructor/source-manifest.json',json.dumps(manifest))
    links=[]
    for path in sorted((folder/'data/certificates').glob('*.json')):
        site.write('sequence-constructor/certificates/'+path.name,path.read_text(encoding='utf-8'))
        links.append('<li><a download href="certificates/'+path.name+'">'+path.stem+'</a></li>')
    from sequence_hub import render_source
    body='<div class="sequence-hub"><h1>Bounded browser operator construction</h1><p><a href="../sequence-library.html#sbc01-constructor">Open the selected-pair constructor</a> · <a download href="../'+ARCHIVE+'">Download the complete replay packet</a> · <a href="archive.json">Archive hash</a></p><details><summary>17 independently checked examples in three modes</summary><ul>'+''.join(links)+'</ul></details>'
    for name in ['PROOFS.md','PROOFS_CORE.md','PROOFS_CHECKER.md','GAPS.md','README.md']:body+=render_source((folder/name).read_text(encoding='utf-8'))
    site.page('sequence-constructor/proofs.html','Bounded browser constructor proofs and limits',body+'</div>')
    css=(site.root/'website/assets/sequence-constructor.css').read_bytes();site.write('assets/sequence-constructor.css',css.decode('utf-8'))
    return metadata
def panel(site):
    css='assets/sequence-constructor.css?v='+sha((site.root/'website/assets/sequence-constructor.css').read_bytes())[:12]
    return '<link rel="stylesheet" href="'+css+'">'+'''<section id="sbc01-constructor" class="sov-card" aria-labelledby="sbc01-heading" data-status="idle"><h3 id="sbc01-heading">Construct an operator for this pair</h3><p>Uses the source and target above. A bounded construction may be unavailable even when the broader membership index admits the pair. These constructors work over Q with aligned local indices; original offsets are retained.</p><p id="sbc01-js-note">Enable JavaScript to construct and check an operator here. The portable constructor and the checked examples below remain available without JavaScript.</p><form id="sbc01-form" hidden><div class="sbc-controls"><label for="sbc01-mode">Constructor family<select id="sbc01-mode"><option value="causal">Regular rational multiplier · full</option><option value="full">Four-lane polynomial operator · full</option><option value="tail">Four-lane polynomial operator · tail</option></select></label><button type="submit" id="sbc01-build">Construct and check</button><button type="button" id="sbc01-cancel" disabled>Cancel</button></div><label class="sbc-import" for="sbc01-import">Check an exported certificate<input id="sbc01-import" type="file" accept="application/json,.json"></label></form><p id="sbc01-status" role="status" aria-live="polite">No operator has been constructed.</p><div id="sbc01-result"></div><p><a id="sbc01-export" hidden download>Download the checked certificate</a></p><details><summary>Bounds, scope and source records</summary><p>Input degree at most 16, coefficient strings at most 64 digits, forward shifts and polynomial weights through degree 3. Tail residual polynomials have degree at most 4 and are charged as finite DATA. An operation, bit-size or time limit returns unavailable. A failed bounded search is not a general impossibility result.</p><p>Full mode requires zero residual. Tail mode reports its finite correction and cutoff; that data does not become a source-only full-index operator. Certificates concern the fixed loaded models. Source identities remain CONDITIONAL, and this edition admits no new labels.</p><p>The selected pair and constructor family use the existing workspace sharing and notebook controls. Constructors run in a separate worker; every accepted certificate passes a separate exact checker.</p><p><a href="sequence-constructor/proofs.html">Proofs, portable replay and source assumptions</a> · <a download href="'''+ARCHIVE+'''">Download SBC-01</a> · <a href="sequence-constructor/archive.json">Archive hash</a></p></details></section>'''
