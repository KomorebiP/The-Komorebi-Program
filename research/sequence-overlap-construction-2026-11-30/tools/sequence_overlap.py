"""SOV-01 static accounting and certified operator journeys for the workspace."""
import hashlib,html,json,zipfile
EDITION='research/sequence-overlap-construction-2026-11-30'
ARCHIVE='downloads/komorebi-sequence-overlap-construction-sov01.zip'
def digest(raw):return hashlib.sha256(raw).hexdigest()
def build(site):
    folder=site.root/EDITION;manifest=json.loads((folder/'MANIFEST_SHA256.json').read_bytes())
    members={p.relative_to(folder).as_posix() for p in folder.rglob('*') if p.is_file() and '__pycache__' not in p.parts and p.suffix!='.pyc'}
    if {r['path'] for r in manifest['files']}|{'MANIFEST_SHA256.json'}!=members:raise ValueError('Overlap packet member set changed')
    for row in manifest['files']:
        raw=(folder/row['path']).read_bytes()
        if len(raw)!=row['size_bytes'] or digest(raw)!=row['sha256']:raise ValueError('Overlap packet changed: '+row['path'])
    archive=site.output/ARCHIVE;archive.parent.mkdir(parents=True,exist_ok=True)
    with zipfile.ZipFile(archive,'w',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for name in sorted(members):
            info=zipfile.ZipInfo('Komorebi_Sequence_Overlap_Construction_SOV01/'+name,date_time=(2026,11,30,0,0,0));info.create_system=3;info.compress_type=zipfile.ZIP_DEFLATED;z.writestr(info,(folder/name).read_bytes())
    metadata=dict(edition='SOV-01',url=ARCHIVE,bytes=archive.stat().st_size,sha256=digest(archive.read_bytes()),source_identity='CONDITIONAL',new_oeis_labels=0)
    site.write('sequence-overlap/archive.json',json.dumps(metadata));site.write('sequence-overlap/source-manifest.json',json.dumps(manifest))
    table=json.loads((folder/'data/scope-overlaps.json').read_bytes());site.write('sequence-overlap/scope-overlaps.json',json.dumps(table,indent=2)+'\n')
    for path in (folder/'data/certificates').glob('*.json'):site.write('sequence-overlap/certificates/'+path.name,path.read_text(encoding='utf-8'))
    from sequence_hub import render_source
    proof='<div class="sequence-hub"><h1>Overlap and constructed lane operators</h1><p><a href="../sequence-library.html#sov01-accounting">Open the sequence workspace</a> · <a download href="../'+ARCHIVE+'">Download the complete replay packet</a> · <a href="archive.json">Archive hash</a></p>'
    for name in ['PROOFS.md','GAPS.md','README.md']:proof+=render_source((folder/name).read_text(encoding='utf-8'))
    site.page('sequence-overlap/proofs.html','Scope intersections and constructed lane operators',proof+'</div>')
    css=(site.root/'website/assets/sequence-overlap.css').read_bytes();site.write('assets/sequence-overlap.css',css.decode())
    return table,metadata
def section(site,table,archive):
    count=lambda v:format(v,',');rows=[]
    for row in table['moduli']:
        rows.append('<tr data-sov-modulus="'+str(row['modulus'])+'"><th scope="row">'+str(row['modulus'])+'</th>'+''.join('<td>'+count(row[k])+'</td>' for k in ['modular','outside_causal','outside_full','outside_tail'])+'</tr>')
    folder=site.root/EDITION;examples=[]
    for path in sorted((folder/'data/certificates').glob('*.json')):
        cert=json.loads(path.read_bytes());a=cert['source']['archive_id'];b=cert['target']['archive_id'];cost=cert['description_bytes'];lines=[]
        for r,terms in enumerate(cert['operators']):
            def term(t):return t['coefficient']+('*n^'+str(t['degree']) if t['degree'] else '')+'*a_'+str(t['source_lane'])+'(n'+('+'+str(t['shift']) if t['shift'] else '')+')'
            lines.append('b_'+str(r)+'(n) = '+(' + '.join(term(t) for t in terms) or '0'))
        examples.append('<details class="sov-example"><summary>A%06d → A%06d</summary><p>For every local lane index n ≥ 0, with a_j(n)=a(4n+j):</p><pre>'%(a,b)+html.escape('\n'.join(lines))+'</pre><p>Encoding bytes: source '+count(cost['source'])+'; target '+count(cost['target'])+'; operator '+count(cost['operator'])+'; certificate '+count(cost['certificate_without_cost_field'])+' before its cost field. These are description costs, with no compression claim.</p><p><button hidden type="button" data-sov-pair="%d,%d" data-sov-grammar="full">Check these models in Connections</button> <a download href="sequence-overlap/certificates/'%(a,b)+path.name+'">Download the exact certificate</a></p></details>')
    return '''<section id="sov01-accounting" class="sov-card" aria-labelledby="sov01-heading"><h3 id="sov01-heading">What does each scope add?</h3><p>Modulo 900 contributes <strong>12,160 additional ordered model-label pairs</strong> beyond either rational union. Of the 27,041 pairs outside the causal class, 14,881 are already in the four-lane full-index union.</p><p>The full rational union has 1,419,567,794 pairs; the alternative tail union has 1,432,502,749. Each row below compares one modular scope with those fixed sets. These are overlapping endpoint classifications, not counts of unique formulas. Source identities remain <strong>CONDITIONAL</strong>.</p><details><summary>Inspect all 16 exact overlap counts</summary><div class="sov-scroll" tabindex="0" role="region" aria-label="Per-modulus accounting table"><table><caption>Ordered nonself pairs among 41,013 archived model labels; ineligible modular endpoints omitted</caption><thead><tr><th scope="col">Modulus</th><th scope="col">Modular pairs</th><th scope="col">Outside causal</th><th scope="col">Outside full union</th><th scope="col">Outside tail union</th></tr></thead><tbody>'''+''.join(rows)+'''</tbody></table></div><p>Do not add rows or full/tail totals. Adding one “outside” count to its corresponding rational total gives a union of alternative typed endpoint predicates; modular membership does not imply exact integer equality.</p><p><a download href="sequence-overlap/scope-overlaps.json">Download intersections and unions as JSON</a></p></details><h4>From membership to an explicit operator</h4><p>These 12 full-index constructions were checked by a separate exact polynomial implementation, including source hashes and offsets. Expand an example to inspect all four lane formulas. The replay packet includes a command-line builder bounded by shifts 0–3 and polynomial weights of degree 0–3; unavailable is not general nonmembership.</p>'''+''.join(examples)+'''<details><summary>Worked comparison: the arithmetic scope changes the answer</summary><p>A000035 → A069476 has a polynomial four-lane operator: a_1(n)=1 and b_r(n)=1800+720r+2880n. A000045 → A069476 is admitted modulo 900 and excluded from both rational unions. Both statements concern the fixed archived local models, with their original offsets retained.</p><p><button hidden type="button" data-sov-pair="45,69476" data-sov-grammar="modular">Check the modulo 900 example</button></p></details><p><a href="sequence-overlap/proofs.html">Read proofs, bounds and replay commands</a> · <a download href="'''+ARCHIVE+'''">Download SOV-01</a> · <a href="sequence-overlap/archive.json">Check the archive hash</a></p><p id="sov01-status" role="status" aria-live="polite"></p></section>'''
