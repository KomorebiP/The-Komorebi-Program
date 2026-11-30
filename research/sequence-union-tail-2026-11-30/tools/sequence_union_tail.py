"""SUT-01 combined modular accounting and certified-tail journeys. Komorebi P."""
import hashlib,html,json,zipfile
EDITION='research/sequence-union-tail-2026-11-30'
ARCHIVE='downloads/komorebi-sequence-union-tail-sut01.zip'
def sha(raw):return hashlib.sha256(raw).hexdigest()
def build(site):
    folder=site.root/EDITION;manifest=json.loads((folder/'MANIFEST_SHA256.json').read_bytes())
    members={p.relative_to(folder).as_posix() for p in folder.rglob('*') if p.is_file() and '__pycache__' not in p.parts and p.suffix!='.pyc'}
    if {r['path'] for r in manifest['files']}|{'MANIFEST_SHA256.json'}!=members:raise ValueError('Union/tail packet member set changed')
    for row in manifest['files']:
        raw=(folder/row['path']).read_bytes()
        if sha(raw)!=row['sha256'] or len(raw)!=row['size_bytes']:raise ValueError('Union/tail packet changed: '+row['path'])
    target=site.output/ARCHIVE;target.parent.mkdir(parents=True,exist_ok=True)
    with zipfile.ZipFile(target,'w',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for name in sorted(members):
            info=zipfile.ZipInfo('Komorebi_Sequence_Union_Tail_SUT01/'+name,date_time=(2026,11,30,0,0,0));info.create_system=3;info.compress_type=zipfile.ZIP_DEFLATED;z.writestr(info,(folder/name).read_bytes())
    metadata=dict(edition='SUT-01',url=ARCHIVE,bytes=target.stat().st_size,sha256=sha(target.read_bytes()),source_identity='CONDITIONAL',new_oeis_labels=0)
    site.write('sequence-union-tail/archive.json',json.dumps(metadata));site.write('sequence-union-tail/source-manifest.json',json.dumps(manifest))
    counts=json.loads((folder/'data/global-counts.json').read_bytes());site.write('sequence-union-tail/global-counts.json',json.dumps(counts,indent=2)+'\n')
    for path in (folder/'data/certificates').glob('*.json'):site.write('sequence-union-tail/certificates/'+path.name,path.read_text(encoding='utf-8'))
    from sequence_hub import render_source
    body='<div class="sequence-hub"><h1>Deduplicated modular scopes and certified tail operators</h1><p><a href="../sequence-library.html#sut01-accounting">Open Connections</a> · <a download href="../'+ARCHIVE+'">Download the complete replay packet</a> · <a href="archive.json">Archive hash</a></p>'
    for name in ['PROOFS.md','PROOFS_TAIL.md','GAPS.md','README.md']:body+=render_source((folder/name).read_text(encoding='utf-8'))
    site.page('sequence-union-tail/proofs.html','Modular union and certified tail proofs',body+'</div>')
    return counts,metadata
def pair_button(a,b,scope,modulus=900):
    return '<button hidden type="button" data-sut-pair="%d,%d" data-sut-scope="%s" data-sut-modulus="%d">Check these models in Connections</button>'%(a,b,scope,modulus)
def section(site,counts,metadata):
    number=lambda v:format(v,',');rows=[]
    for key,label in [('causal','Causal rational'),('full','Full rational union'),('tail','Tail rational union')]:
        rows.append('<tr><th scope="row">'+label+'</th>'+''.join('<td>'+number(v)+'</td>' for v in [counts['rational'][key],counts['outside'][key],counts['typed_unions'][key]])+'</tr>')
    tail=tail_examples(site)
    return '''<section id="sut01-accounting" class="sov-card" aria-labelledby="sut01-heading"><h3 id="sut01-heading">All modular scopes, counted once</h3><p>The union of the 16 declared modular scopes contains <strong>'''+number(counts['modular_union'])+''' ordered nonself model-label pairs</strong>. Every pair is counted once, even when several moduli admit it.</p><p>This means membership at <strong>at least one</strong> listed modulus. The union reduces exactly to the four prime scopes 2, 3, 5 and 7. It does not assert simultaneous validity or an exact integer operator. Source identities remain <strong>CONDITIONAL</strong>.</p><details><summary>Compare the combined modular set with the rational sets</summary><p>On narrow screens, scroll the table horizontally to inspect every column.</p><div class="sov-scroll" tabindex="0" role="region" aria-label="Combined arithmetic scope accounting"><table><caption>Ordered nonself pairs among the same 41,013 archived model labels</caption><thead><tr><th scope="col">Rational scope</th><th scope="col">Rational pairs</th><th scope="col">Additional modular pairs</th><th scope="col">Typed endpoint union</th></tr></thead><tbody>'''+''.join(rows)+'''</tbody></table></div><p>Full and tail are alternatives. Do not add their totals. These are endpoint classifications across arithmetic scopes, not counts of unique formulas. Coverage remains 89,624 labels; this edition admits no new labels.</p><p><a download href="sequence-union-tail/global-counts.json">Download complete intersections, unions and projection checks</a></p></details><h4>Tail identities with explicit boundary data</h4><p>The browser checks membership; the downloaded builder constructs operators. The examples below include exact residual polynomials and sufficient cutoffs. Finite boundary data is charged as part of each certificate and does not become a source-only full-index operator.</p>'''+tail+'''<p><a href="sequence-union-tail/proofs.html">Proofs, bounds and replay commands</a> · <a download href="'''+ARCHIVE+'''">Download SUT-01</a> · <a href="sequence-union-tail/archive.json">Archive hash</a></p><p id="sut01-status" role="status" aria-live="polite"></p></section>'''
def tail_examples(site):
    # Certificate formatting is bound to the new tail schema below; it is kept
    # separate from predecessor full-index examples and their frozen packet.
    paths=sorted((site.root/EDITION/'data/certificates').glob('*.json'))
    return '<details class="sut-gallery"><summary>Inspect '+str(len(paths))+' checked tail constructions</summary>'+''.join(tail_example(path) for path in paths)+'</details>'
def tail_example(path):
    cert=json.loads(path.read_bytes());a=cert['source']['archive_id'];b=cert['target']['archive_id'];boundary=cert['boundary'];lines=[]
    for r,terms in enumerate(cert['operators']):
        parts=[]
        for term in terms:
            parts.append(term['coefficient']+('*n^'+str(term['degree']) if term['degree'] else '')+'*a_'+str(term['source_lane'])+'(n'+('+'+str(term['shift']) if term['shift'] else '')+')')
        lines.append('b_'+str(r)+'(n) = '+(' + '.join(parts) or '0')+' + [z^n]E_'+str(r)+'(z)')
        lines.append('E_'+str(r)+' coefficients, ascending: '+', '.join(cert['residuals'][r]))
    c=cert['description_bytes'];costs='; '.join(label+' '+format(c[key],',') for key,label in [('source','source'),('target','target'),('operator','operator'),('boundary','boundary data'),('other_payload','other payload')])
    return '<details class="sut-example"><summary>A%06d → A%06d · lane cutoff %d</summary><p>Aligned local lanes a_j(n)=a(4n+j). The following corrected identities hold for every n ≥ 0; the residual term vanishes in every lane for n ≥ %d (safe local sequence cutoff %d).</p><pre>'%(a,b,boundary['lane_cutoff'],boundary['lane_cutoff'],boundary['safe_local_cutoff'])+html.escape('\n'.join(lines))+'</pre><p>Cutoffs describe this printed operator; no global minimum over operators is claimed. Archived offsets: source '+str(cert['source']['offset'])+'; target '+str(cert['target']['offset'])+'.</p><p>Compact UTF-8 JSON bytes, disjoint components: '+costs+'. Complete payload: '+format(c['full_payload'],',')+' bytes. The total includes the components; do not add it again. No compression gain is claimed.</p><p>'+pair_button(a,b,'tail')+' <a download href="sequence-union-tail/certificates/'+path.name+'">Download the exact tail certificate</a></p></details>'
