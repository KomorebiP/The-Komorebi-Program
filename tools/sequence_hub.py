"""One front door for sequence tools and scoped inventories. Author: Komorebi P."""
import hashlib,html,json,posixpath,re,shutil,zipfile
from pathlib import Path
EDITION='research/sequence-federation-2026-11-28'
ARCHIVE='downloads/komorebi-sequence-library-federation-shub01.zip'
SECTIONS=[('Sequence','library-search'),('Formulas','sequence-formulas'),('Connections','transfer-census'),('Congruences','sequence-congruences'),('Tools','sequence-tools'),('Sources','sequence-sources')]
e=lambda x:html.escape(str(x),quote=True)
def render_source(text):
    """Preserve the source's headings, paragraphs and code without a dependency."""
    def inline(s):return re.sub(r'`([^`]+)`',r'<code>\1</code>',e(s))
    out=[]
    for block in re.split(r'\n\s*\n',text.strip()):
        lines=block.splitlines();heading=re.match(r'^(#{1,6})\s+(.*)',lines[0])
        if heading:
            level=min(6,len(heading[1])+1);out.append('<h'+str(level)+'>'+inline(heading[2])+'</h'+str(level)+'>')
            if len(lines)>1:out.append('<p>'+inline(' '.join(lines[1:]))+'</p>')
        elif block.startswith('```') or block.startswith('    '):out.append('<pre class="sh-source-text">'+e(block)+'</pre>')
        else:out.append('<p>'+inline(' '.join(lines))+'</p>')
    return ''.join(out)
def load(root):
    folder=root/EDITION
    for row in json.loads((folder/'MANIFEST_SHA256.json').read_bytes())['files']:
        p=(folder/row['path']).resolve()
        if not p.is_relative_to(folder.resolve()) or not p.is_file() or p.stat().st_size!=row['size_bytes'] or hashlib.sha256(p.read_bytes()).hexdigest()!=row['sha256']:raise ValueError('Sequence federation source changed: '+row['path'])
    data=json.loads((folder/'data/inventory.json').read_bytes())
    assert data['full_transfer_union']==1419567794 and data['coverage_labels']==89491
    return folder,data
def navigation(page):
    target=posixpath.relpath('sequence-library.html',posixpath.dirname(page) or '.')
    return '<nav class="sequence-hub-nav" data-sequence-hub-nav aria-label="Sequence Library sections">'+''.join('<a href="'+target+'#'+anchor+'">'+label+'</a>' for label,anchor in SECTIONS)+'</nav>'
def is_sequence_page(page):
    return page.startswith(('sequence-','sequence/','sequences/','graph-formulas','generalized-families/')) or page=='sequences.html'
def add_navigation(site,page,body):
    if not is_sequence_page(page):return body
    css=site.rel('assets/sequence-hub.css',page)
    if hasattr(site,'root'):css+='?v='+hashlib.sha256((site.root/'website/assets/sequence-hub.css').read_bytes()).hexdigest()[:12]
    if 'data-sequence-hub-nav' not in body:
        body=navigation(page)+body
    return '<link rel="stylesheet" href="'+css+'">'+body
def overview(root,total,representations):
    _,d=load(root)
    from sequence_coverage_extension import load as load_coverage
    _,coverage,_,_,_,_,_=load_coverage(root)
    stats=[('1,419,567,794','full-index rational / four-lane endpoint pairs','#transfer-census'),('984,131,333','causal endpoint pairs modulo 900','#transfer-census'),(f'{coverage["union_labels"]:,} / {coverage["population"]:,}','labels in the accepted coverage union','sequence-coverage.html'),(f'{total:,}','interactive catalogue records','#library-search')]
    cards=''.join('<a class="sh-stat" href="'+url+'"><strong>'+value+'</strong><span>'+label+'</span></a>' for value,label,url in stats)
    return '<section class="sequence-hub" id="collections"><h2>What the collection counts mean</h2><p>The library brings together reusable formulas, constructions, proofs and tools. OEIS is a source of leads and comparisons for extending that work; coverage measures one part of the library.</p><div class="sh-stats">'+cards+'</div><p class="sh-scope">The two large numbers count allowed directed source → target connections between archived model labels, excluding a label paired with itself. A connection may have a formula for its operator, but these totals are not counts of stored formulas. A label can participate in many connections.</p><dl><dt>1,419,567,794 full-index connections</dt><dd>Among 41,013 labels, a causal rational multiplier or a four-lane polynomial forward-shift operator connects the fixed aligned-local models from their initial index. This is the rational / four-lane union.</dd><dt>984,131,333 connections modulo 900</dt><dd>A causal multiplier connects eligible fixed models using arithmetic in Z/900Z. This is a different operator and arithmetic scope: agreement modulo 900 does not establish equality over the integers.</dd></dl><p>These scopes overlap. Do not add them. Neither measures how many independent or historically new identities we have.</p><p>The interactive catalogue has '+f'{total:,}'+' records and '+f'{representations:,}'+' stored formula representations. <a href="#sequence-formulas">Search maintained formulas</a>, <a href="#sh-model-panel">inspect an exact P/Q model</a>, or <a href="#transfer-census">check one connection and its certificate</a>. OEIS identities attached to archived models retain their stated conditional status.</p></section>'
def census(root):
    _,d=load(root)
    rows=''.join('<tr><th scope="row">'+str(r['modulus'])+'</th><td>'+f'{r["eligible"]:,}'+'</td><td>'+f'{r["pairs"]:,}'+'</td><td>'+f'{r["overlap_with_rational_causal"]:,}'+'</td><td>'+f'{r["outside_rational_causal"]:,}'+'</td></tr>' for r in d['modular'])
    return '''<section class="sequence-hub" id="transfer-census"><h2>Transfers and congruences: the full scale</h2><p>Counts below concern ordered, nonself label endpoints, under the specified operator grammar. Billions of admissible pairs are represented by compact classifications and certificates; they are not billions of materialized formula rows.</p><div class="sh-scroll sh-scopes" tabindex="0" role="region" aria-label="Rational and stable transfer scopes"><table role="table"><thead><tr><th scope="col">Scope</th><th scope="col">Endpoint pairs</th><th scope="col">Meaning</th></tr></thead><tbody><tr><th scope="row">Rational / four-lane union, full index</th><td>1,419,567,794</td><td>Deduplicated causal-rational and four-lane polynomial forward-shift union, 41,013 labels.</td></tr><tr><th scope="row">Same union, eventual tail</th><td>1,432,502,749</td><td>Alternative domain with finite initial differences omitted. Do not add to the full-index count.</td></tr><tr><th scope="row">Causal rational subfamily</th><td>1,359,887,866</td><td>Regular rational multiplier between fixed aligned-local series.</td></tr><tr><th scope="row">Stable integral quotient, all primes</th><td>853,585,213</td><td>A separate stronger arithmetic predicate on 41,012 eligible labels.</td></tr></tbody></table></div><h3>Modulus-specific causal pairs</h3><p>Each row is a different arithmetic scope. The overlap columns compare with the <em>rational causal subfamily on the same eligible cohort</em>, not the larger four-lane union. Do not sum rows or add a row to the rational union.</p><div class="sh-scroll" tabindex="0" role="region" aria-label="Congruence census by modulus"><table><thead><tr><th scope="col">Modulus</th><th scope="col">Eligible labels</th><th scope="col">Causal pairs</th><th scope="col">Also rational causal</th><th scope="col">Outside rational causal</th></tr></thead><tbody>'''+rows+'''</tbody></table></div><p>In particular, modulo 900: 984,131,333 = 984,104,292 overlapping pairs + 27,041 outside the comparable rational causal class. These 27,041 are not asserted disjoint from the larger four-lane union. A114969 is excluded at even moduli and in the stable integral cohort under its archived representation; that exclusion is not an impossibility theorem.</p>
<details open><summary>Inspect the causal rational subfamily</summary><p>Check two labels from the 41,013-model cohort. This lookup uses exact numerator valuations. It concerns fixed aligned-local rational models and does not assert a universal map between recurrence solution spaces.</p><form id="sh-pair-form" hidden><div class="sh-pair"><label for="sh-source">Source A-number<input id="sh-source" value="A000079" pattern="[Aa]?[0-9]{1,6}" maxlength="7" required></label><label for="sh-target">Target A-number<input id="sh-target" value="A000045" pattern="[Aa]?[0-9]{1,6}" maxlength="7" required></label><button>Check causal transfer</button></div></form><p id="sh-pair-result" role="status" aria-live="polite">Without JavaScript, use the <a href="sequence-federation/cohort.json">cohort valuation index</a> and the criterion in the proof notes.</p></details><p>All OEIS source identifications remain <strong>CONDITIONAL</strong>. The original census theorems are scoped exact results for their declared models. The preserved SHUB-01 audit recomputed the causal count and checked receipt arithmetic. KCE-03 adds coverage without rerunning the full lane or modular-ideal algorithms. No new Lean verification or historical novelty is claimed.</p><p><a href="sequence-federation/proofs.html">Read the exact scope and counting proofs</a> · <a href="sequence-federation/inventory.json">Machine-readable inventory</a></p></section>'''
def tools_and_sources():
    groups=[('Formulas and families',[('Interactive record search','#library-search'),('Graph and array formulas (537 records)','graph-formulas.html'),('Generalized family definitions','generalized-families/index.html'),('Closed-form theorems and calculators','sequence-closed-forms.html'),('Hankel determinants: proofs and calculators','sequence-hankel-final.html')]),('Transfer and comparison tools',[('Finite-window convolution transfers','sequence-transfers.html'),('Formula connection network','sequence-network.html'),('Compare exact stored data','sequence-compare.html'),('Research families and connections','sequence-research.html'),('Modular dynamics','sequence-modular.html')]),('Coverage and discovery',[('Accepted OEIS-label coverage','sequence-coverage.html'),('Identify stored terms','sequence-identify.html'),('OEIS reference lookup','sequence-oeis.html'),('Research notebooks','sequence-workspace.html'),('Curated sequence generators','sequence-explorer.html')])]
    cards=''.join('<div><h3>'+title+'</h3><ul>'+''.join('<li><a href="'+url+'">'+label+'</a></li>' for label,url in links)+'</ul></div>' for title,links in groups)
    return '<section class="sequence-hub" id="sequence-tools"><h2>All sequence workspaces</h2><p>These tools share this library as their entry point. Existing links and record IDs remain available.</p><div class="sh-tools">'+cards+'</div></section><section class="sequence-hub" id="sequence-sources"><h2>Proofs, inventories and downloads</h2><ul><li><a href="sequence-workspace/proofs.html">UWS-01: unified workspace, complete compact connection indexes and certificate checks</a> · <a download href="downloads/komorebi-sequence-workspace-uws01.zip">Download the standalone audit packet</a> · <a href="sequence-workspace/metadata.json">Scoped index metadata</a></li><li><a href="sequence-coverage/parser-audit.html">KPA-01: independent parsing of all 133 KCE-03 declarations</a> · <a download href="downloads/komorebi-source-parser-audit-kpa01.zip">Parser audit packet and negative controls</a></li><li><a href="sequence-coverage/proofs.html">KCE-03: 133 new guarded quadratic floor and ceiling models</a> · <a download href="downloads/komorebi-quadratic-source-coverage-kce03.zip">New coverage audit packet</a> · <a href="sequence-coverage/current-summary.json">Current union and archive hashes</a></li><li><a href="sequence-models/proofs.html">Constructive rational model witnesses and independent checks</a> · <a download href="downloads/komorebi-sequence-inspector-sins01.zip">Download the SINS-01 model inspection packet</a> · <a href="sequence-models/archive.json">Archive SHA-256</a></li><li><a href="sequence-federation/proofs.html">Rational and congruence census definitions, proofs and limitations</a> · <a download href="'+ARCHIVE+'">Download the compact federation inventory and audit (ZIP)</a></li><li><a href="sequence-coverage/proofs.html">Coverage construction proofs and gaps</a> · <a download href="downloads/komorebi-restored-source-coverage-kce02.zip">Coverage audit packet</a></li><li><a href="graph-formulas/definitions.html">Graph and array source definitions</a></li><li><a href="sequence-federation/current-inventory.json">Current scoped counts</a> · <a href="sequence-federation/inventory.json">Historical SHUB-01 inventory</a> · <a href="sequence-federation/source-manifest.json">Federation packet hashes</a> · <a href="sequence-federation/archive.json">Archive SHA-256</a></li></ul><p>The packet preserves original proof and status excerpts and input hashes. Record locations, inherited payloads and formula rows are kept separate; no global semantically distinct formula total has been established.</p></section>'
def build(site):
    folder,d=load(site.root)
    for name in ('inventory.json','cohort.json'):site.write('sequence-federation/'+name,(folder/'data'/name).read_text(encoding='utf-8'))
    site.write('sequence-federation/source-manifest.json',(folder/'MANIFEST_SHA256.json').read_text(encoding='utf-8'))
    target=site.output/ARCHIVE;target.parent.mkdir(parents=True,exist_ok=True)
    with zipfile.ZipFile(target,'w',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for p in sorted(folder.rglob('*'),key=lambda p:tuple(x.lower() for x in p.relative_to(folder).parts)):
            if p.is_file() and '__pycache__' not in p.parts and p.suffix!='.pyc':
                info=zipfile.ZipInfo('Komorebi_Sequence_Library_Federation_SHUB01/'+p.relative_to(folder).as_posix(),date_time=(2026,11,28,0,0,0));info.create_system=3;info.compress_type=zipfile.ZIP_DEFLATED;z.writestr(info,p.read_bytes())
    archive=dict(url=ARCHIVE,sha256=hashlib.sha256(target.read_bytes()).hexdigest(),bytes=target.stat().st_size)
    site.write('sequence-federation/archive.json',json.dumps(archive))
    body='<h1>Sequence federation: counting proofs and source scopes</h1><p><a href="../sequence-library.html#transfer-census">Back to the Sequence Library census</a></p>'
    for name in ('PROOFS.md','GAPS.md','inputs/round2-proofs.md','inputs/congruence-v2-proofs.md','inputs/congruence-v3-proofs.md'):
        body+='<article>'+render_source((folder/name).read_text(encoding='utf-8'))+'</article>'
    site.page('sequence-federation/proofs.html','Sequence federation proofs and scopes',body)
    site.search.append(dict(title='Sequence transfer and congruence census',group='Collection',kind='Examples',url='sequence-library.html#transfer-census',text='1,419,567,794 full-index rational transfer endpoint pairs; 984,131,333 causal pairs modulo 900. Scoped counts, overlap and causal model lookup.',work_ids=[]))
    from sequence_model_inspector import build_models,build_research
    inspector_archive=build_research(site)
    inspected=build_models(site)
    from sequence_coverage_extension import load as load_coverage
    _,coverage,_,_,_,_,_=load_coverage(site.root)
    current=dict(d,coverage_labels=coverage['union_labels'],coverage_edition='KCE-03',historical_shub01_coverage_labels=d['coverage_labels'],historical_census_edition='SHUB-01',historical_census_verification=d['verification_this_release'],verification_this_release='KCE-03 adds 133 independently checked guarded quadratic-floor labels. Rational and modular counts retain the SHUB-01 audit; their full incidence algorithms are not rerun.')
    site.write('sequence-federation/current-inventory.json',json.dumps(current))
    return dict(full_transfer_union=d['full_transfer_union'],tail_transfer_union=d['tail_transfer_union'],cohort_labels=d['cohort_labels'],moduli=len(d['modular']),coverage_labels=coverage['union_labels'],archive=archive,inspectable_models=len(inspected),inspector_archive=inspector_archive)
