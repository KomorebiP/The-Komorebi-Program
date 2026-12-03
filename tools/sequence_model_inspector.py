"""Source-bound rational model delivery and typed discovery. Author: Komorebi P."""
import collections,gzip,hashlib,html,json,zipfile
from pathlib import Path

EDITION='research/sequence-inspector-2026-11-28'
ARCHIVE='downloads/komorebi-sequence-inspector-sins01.zip'
esc=lambda x:html.escape(str(x),quote=True)
dump=lambda x:json.dumps(x,ensure_ascii=True,separators=(',',':'))+'\n'

def models(root):
    from sequence_hub import load
    folder,_=load(root)
    with gzip.open(folder/'inputs/rational-models.jsonl.gz','rt',encoding='utf-8') as f:rows=[json.loads(line) for line in f]
    result=[]
    for r in rows:
        if not r['q'] or not r['q'][0]:raise ValueError('Rational denominator is not regular')
        result.append(dict(id='A%06d'%r['id'],record_id='SINS-01:model:A%06d'%r['id'],offset=r['offset'],valuation=next((i for i,c in enumerate(r['p']) if c),None),p=list(map(str,r['p'])),q=list(map(str,r['q'])),canonical_object_id=r['canonical_object_id'],source_identity='CONDITIONAL'))
    if len(result)!=41013 or len({r['id'] for r in result})!=41013:raise ValueError('Rational model population changed')
    return result

def assets(root):
    return hashlib.sha256(b''.join((root/'website/assets'/n).read_bytes() for n in ('sequence-hub-ui.mjs','sequence-rational-core.mjs'))).hexdigest()[:12]

def finder():
    return '''<div class="sequence-hub sh-discovery"><h2>Search every collection</h2><p>Find an identifier, formula or topic across the interactive records, generalized families, graph formulas, coverage admissions and all 41,013 rational model labels. Rational models are searchable by A-number and archived sequence name, as well as offset and valuation. Display names come from the pinned Stage22 catalogue; model source identities remain CONDITIONAL.</p><form id="sh-find-form" role="search" hidden><label for="sh-find-query">Identifier, formula or topic</label><input id="sh-find-query" type="search" maxlength="200" placeholder="Try A000045, Hankel or bipartite"><label for="sh-find-scope">Collection</label><select id="sh-find-scope"><option value="">All collections</option><option value="interactive">Interactive records</option><option value="generalized">Generalized families</option><option value="graph">Graph and array formulas</option><option value="coverage">Coverage admissions</option><option value="rational">Rational models</option></select><button>Find across collections</button><button type="button" id="sh-find-more" hidden>Show 50 more</button></form><p id="sh-find-status" role="status" aria-live="polite">Without JavaScript, browse the <a href="sequence-models/index.html">complete rational model directory</a>, <a href="sequence-library/index.html">interactive index</a>, <a href="graph-formulas.html">graph atlas</a>, <a href="generalized-families/index.html">family directory</a> or <a href="sequence-coverage.html#coverage-records">coverage records</a>.</p><div id="sh-find-results"></div><p>Results retain their collection and record namespace. A label appearing in several collections gives several records; this is not a count of unique formulas. Use the advanced interactive search below for exact stored-term matching and specialized filters.</p></div>'''

def build_models(site):
    rows=models(site.root);buckets=collections.defaultdict(list)
    for r in rows:buckets[int(r['id'][1:])//10000].append(r)
    directory=[];manifest=[]
    for bucket,group in sorted(buckets.items()):
        name=f'{bucket:02d}';path='sequence-models/data/'+name+'.json';raw=dump(group)
        # These hashes describe downloadable bytes, independent of the site's
        # text newline conversion or generic JSON compaction policy.
        target=site.output/path;target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes(raw.encode('utf-8'))
        manifest.append(dict(path=path,bytes=len(raw.encode()),sha256=hashlib.sha256(raw.encode()).hexdigest(),models=len(group)))
        title=f'A{bucket*10000:06d}–A{bucket*10000+9999:06d}'
        directory.append('<li><a href="'+name+'.html">'+title+'</a> ('+str(len(group))+' archived model labels) · <a href="data/'+name+'.json">Exact P/Q coefficients (JSON)</a></li>')
        entries=[]
        for r in group:
            # Static pages provide every coefficient through the linked JSON and
            # a bounded preview in the HTML, avoiding megabytes of repeated zeros.
            detail=[]
            for key in ('p','q'):
                nonzero=[(i,v) for i,v in enumerate(r[key]) if v!='0'];preview=nonzero[:40]
                degree='degree '+str(nonzero[-1][0]) if nonzero else 'is the zero polynomial'
                detail.append('<p>'+key.upper()+' '+degree+'. Nonzero terms (exponent: coefficient):</p><pre>'+esc(', '.join(str(i)+': '+v for i,v in preview) or '0')+(' …; full coefficients in JSON' if len(nonzero)>40 else '')+'</pre>')
            entries.append('<details id="'+r['id']+'"><summary>'+r['id']+' · archived offset '+str(r['offset'])+' · valuation '+('infinity (zero)' if r['valuation'] is None else str(r['valuation']))+'</summary>'+''.join(detail)+'<p><a href="../sequence-library.html?model='+r['id']+'#sh-model-panel">Inspect this model</a></p></details>')
        site.page('sequence-models/'+name+'.html',title+' rational models','<div class="sequence-hub"><h1>'+title+': rational models</h1><p><a href="index.html">All model ranges</a> · <a href="../sequence-library.html#library-search">Sequence Library</a> · <a href="data/'+name+'.json">Complete exact coefficients for this range (JSON)</a></p><p>Each F(x)=P(x)/Q(x) is a fixed aligned-local series over Q with CONDITIONAL OEIS source identification. Ascending polynomial powers; archived offsets are retained without shifting the aligned-local series. Coefficients in JSON are decimal strings.</p>'+''.join(entries)+'</div>')
    site.write('sequence-models/manifest.json',dump(dict(schema=1,models=len(rows),source='SHUB-01 inputs/rational-models.jsonl.gz',source_sha256=hashlib.sha256((site.root/'research/sequence-federation-2026-11-28/inputs/rational-models.jsonl.gz').read_bytes()).hexdigest(),files=manifest)))
    site.page('sequence-models/index.html','Rational model directory','<div class="sequence-hub"><h1>All 41,013 rational model labels</h1><p>Browse the fixed aligned-local models used by the causal census. This directory preserves archived offsets, numerator valuations and exact P/Q coefficients. Source identities remain CONDITIONAL. Canonical objects, labels and pairs have separate counting units.</p><p><a href="../sequence-library.html#sh-model-panel">Open the model inspector</a> · <a href="manifest.json">Data hashes</a></p><ul>'+''.join(directory)+'</ul></div>')
    return rows

def build_discovery(site,entries,generalized):
    from graph_formula_atlas import load,evaluate,family_url
    from graph_formula_atlas_transfers import compile_transfers
    _,_,_,_,graphs,_=load(site.root);_,added=compile_transfers(site.root,graphs,evaluate);graphs+=added
    rows=[]
    def add(kind,rid,title,url,text,reading=None,oeis=None):rows.append(dict(collection=kind,id=rid,record_id='SINS-01:'+kind+':'+rid,title=title,url=url,text=text,**({'reading':reading} if reading else {}),**({'oeis':oeis} if oeis else {})))
    for r in entries:add('interactive',r['id'],r['title'],r['url'],' '.join([r.get('kind',''),str(r.get('formula','')),str(r.get('formulas','')),str(r.get('tags',''))]),oeis=r.get('oeis'))
    for r in generalized['families']:add('generalized',r['id'],r['name'] if 'name' in r else r['title'],'generalized-families/'+r['id']+'.html',dump(r),dict(formulas=r['formulas'] if r['id'] in ('GF-SFA11-RECURRENCE-CHANNELS','GF-SFA12-PREFIX-SUMS','GF-SFA14-INTERLEAVED','GF-LINEAR') else [dict(expression=r['formula'],title=r['title'],kind=r['mode'],note='Parameters and domain: '+r['domain']+'. '+r['note'],source=r['source'])]))
    for r in graphs:add('graph',r['id'],r['title'],family_url(r['family'])+'#'+r['id'],r['family']+' '+' '.join(r['oeis'])+' '+r['body'],dict(formulas=[dict(expression=r['body'],title=r['title'],kind=r['family'],source=family_url(r['family'])+'#'+r['id'])]),oeis=r['oeis'])
    from sequence_coverage_extension import load as load_coverage
    _,coverage_status,coverage_models,sources,_,_,_=load_coverage(site.root)
    for r in coverage_models:
        add('coverage',r['oeis_id'],sources[r['id']]['name'],'sequence-coverage.html#'+r['oeis_id'],r['family']+' '+r['source_clause']['body'])
    # Display names come from the hash-pinned recovered Stage22 catalogue.
    # This separate metadata join does not upgrade the P/Q source identities.
    from sequence_workspace_data import load as workspace_data
    _,workspace_pins,archived_names,_,_=workspace_data(site.root)
    from sequence_hub import load as hub_load
    folder,_=hub_load(site.root)
    for rid,offset,v in json.loads((folder/'data/cohort.json').read_bytes()):
        aid='A%06d'%rid;add('rational',aid,aid+' · '+archived_names[rid],'sequence-library.html?model='+aid+'#sh-model-panel','offset '+str(offset)+' valuation '+('infinity zero' if v is None else str(v)))
    if len({(r['collection'],r['id']) for r in rows})!=len(rows):raise ValueError('Duplicate namespaced discovery record')
    counts=dict(collections.Counter(r['collection'] for r in rows))
    assert counts==dict(interactive=2394,generalized=50,graph=537,coverage=coverage_status['admission_records'],rational=41013)
    site.write('sequence-models/discovery.json',dump(dict(schema=1,counts=counts,metadata_source=workspace_pins['metadata_source'],records=rows)))
    return counts

def inspector():
    return '''<section class="sequence-hub" id="sh-model-panel"><h2>Inspect a rational model</h2><p>Read the exact archived ordinary generating function F(x)=P(x)/Q(x). The local coefficient x^k corresponds to the archived sequence index offset+k. Comparing two models here aligns their local k=0; their absolute OEIS indices may differ.</p><form id="sh-model-form" hidden><label for="sh-model-id">A-number from the rational cohort</label><input id="sh-model-id" value="A000045" maxlength="7" pattern="[Aa]?[0-9]{1,6}" required><button>Inspect model</button></form><p id="sh-model-status" role="status" aria-live="polite">Use the <a href="sequence-models/index.html">complete model directory</a> without JavaScript.</p><div id="sh-model-output"></div></section>'''

def build_research(site):
    from sequence_hub import render_source
    folder=site.root/EDITION
    for pin in json.loads((folder/'MANIFEST_SHA256.json').read_bytes())['files']:
        p=(folder/pin['path']).resolve()
        if not p.is_relative_to(folder.resolve()) or not p.is_file() or p.stat().st_size!=pin['size_bytes'] or hashlib.sha256(p.read_bytes()).hexdigest()!=pin['sha256']:raise ValueError('Inspector source packet changed: '+pin['path'])
    target=site.output/ARCHIVE;target.parent.mkdir(parents=True,exist_ok=True)
    with zipfile.ZipFile(target,'w',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for p in sorted(folder.rglob('*'),key=lambda p:tuple(x.lower() for x in p.relative_to(folder).parts)):
            if p.is_file() and '__pycache__' not in p.parts and p.suffix!='.pyc':
                info=zipfile.ZipInfo('Komorebi_Sequence_Inspector_SINS01/'+p.relative_to(folder).as_posix(),date_time=(2026,11,28,0,0,0));info.create_system=3;info.compress_type=zipfile.ZIP_DEFLATED;z.writestr(info,p.read_bytes())
    archive=dict(url=ARCHIVE,sha256=hashlib.sha256(target.read_bytes()).hexdigest(),bytes=target.stat().st_size)
    site.write('sequence-models/archive.json',dump(archive));site.write('sequence-models/source-manifest.json',(folder/'MANIFEST_SHA256.json').read_text(encoding='utf-8'))
    body='<div class="sequence-hub"><h1>Rational model inspection: proofs and independent checks</h1><p><a href="../sequence-library.html#sh-model-panel">Open the inspector</a> · <a href="../'+ARCHIVE+'" download>Download code, inputs and audit packet</a> · <a href="archive.json">Archive hash</a></p>'
    for name in ('PROOFS.md','GAPS.md'):body+=render_source((folder/name).read_text(encoding='utf-8'))
    site.page('sequence-models/proofs.html','Rational model inspection proofs',body+'</div>')
    return archive
