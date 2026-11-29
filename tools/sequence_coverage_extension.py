"""Current coverage union with preserved historical source editions. Komorebi P."""
import collections,csv,hashlib,html,io,json,zipfile
EDITION='research/sequence-quadratic-coverage-2026-11-29'
LEGACY='research/sequence-coverage-2026-11-28'
PAGE='sequence-coverage.html'
ARCHIVE='downloads/komorebi-quadratic-source-coverage-kce03.zip'
FAMILIES={'total_integer_expression':'Integer expressions and finite sums','causal_integer_recurrence':'Causal integer recurrences','integral_Hurwitz_series':'Integral exponential generating functions','acyclic_source_expression':'Expressions with parent sequences','rational_source_normalization':'Rational ordinary generating functions','guarded_quadratic_floor':'Guarded quadratic floors and ceilings'}
esc=lambda x:html.escape(str(x),quote=True)
def rows(p):return [json.loads(line) for line in p.read_text(encoding='utf-8').splitlines()]
def verified(root,edition):
    folder=root/edition
    for r in json.loads((folder/'MANIFEST_SHA256.json').read_bytes())['files']:
        p=(folder/r['path']).resolve()
        if not p.is_relative_to(folder.resolve()) or not p.is_file() or p.stat().st_size!=r['size_bytes'] or hashlib.sha256(p.read_bytes()).hexdigest()!=r['sha256']:raise ValueError('Coverage edition changed: '+edition+'/'+r['path'])
    return folder
def load(root):
    old=verified(root,LEGACY);folder=verified(root,EDITION);status=json.loads((folder/'STATUS.json').read_bytes())
    previous=rows(old/'data/models.jsonl');new=rows(folder/'data/models.jsonl');prior={r['id'] for r in previous};marginal={r['id'] for r in new}
    prior_union=set(json.loads((folder/'data/prior_union_ids.json').read_bytes()));union=set(json.loads((folder/'data/union_covered_ids.json').read_bytes()))
    assert prior_union==set(json.loads((old/'data/union_covered_ids.json').read_bytes())) and len(prior_union)==89491
    assert len(prior)==len(previous)==845 and len(marginal)==len(new)==133 and not marginal&prior_union
    assert union==prior_union|marginal and len(union)==status['union_labels']==89624
    models=sorted(previous+new,key=lambda r:r['id']);sources={r['id']:r for r in rows(old/'data/sources.jsonl')+rows(folder/'data/sources.jsonl')}
    assert len(models)==len(sources)==status['admission_records']==978 and set(sources)==prior|marginal
    assert all(r['evidence_status']=='CONDITIONAL' for r in models)
    assert dict(collections.Counter(r['family'] for r in models))==status['families']
    from sequence_source_parser_audit import check as check_source_parser
    check_source_parser(root,new)
    return folder,status,models,sources,prior,marginal,union
def package(folder,target):
    target.parent.mkdir(parents=True,exist_ok=True)
    with zipfile.ZipFile(target,'w',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for p in sorted(folder.rglob('*'),key=lambda p:tuple(x.lower() for x in p.relative_to(folder).parts)):
            if p.is_file() and '__pycache__' not in p.parts and p.suffix!='.pyc':
                i=zipfile.ZipInfo('Komorebi_Quadratic_Source_Coverage_KCE03/'+p.relative_to(folder).as_posix(),date_time=(2026,11,29,0,0,0));i.create_system=3;i.compress_type=zipfile.ZIP_DEFLATED;z.writestr(i,p.read_bytes())
    raw=target.read_bytes();return dict(url=ARCHIVE,sha256=hashlib.sha256(raw).hexdigest(),bytes=len(raw))
def legacy_exports(site):
    """Retain the prior source routes without importing a Markdown renderer."""
    folder=verified(site.root,LEGACY);status=json.loads((folder/'STATUS.json').read_bytes());url='downloads/komorebi-restored-source-coverage-kce02.zip';target=site.output/url;target.parent.mkdir(parents=True,exist_ok=True)
    with zipfile.ZipFile(target,'w',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        # Preserve the canonical Linux edition's order and ZIP header metadata.
        for p in sorted(folder.rglob('*'),key=lambda p:p.relative_to(folder).as_posix()):
            if p.is_file() and '__pycache__' not in p.parts and p.suffix!='.pyc':
                i=zipfile.ZipInfo('Komorebi_Restored_Source_Coverage_KCE02/'+p.relative_to(folder).as_posix(),date_time=(2026,11,28,0,0,0));i.create_system=3;i.compress_type=zipfile.ZIP_DEFLATED;z.writestr(i,p.read_bytes())
    archive=dict(url=url,sha256=hashlib.sha256(target.read_bytes()).hexdigest(),bytes=target.stat().st_size)
    for name in ('STATUS.json','INPUT_SHA256.json','MANIFEST_SHA256.json','OEIS_LICENSE.txt'):
        p=site.output/'sequence-coverage/sources'/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes((folder/name).read_bytes())
    for name in ('models.jsonl','sources.jsonl','parents.jsonl','union_covered_ids.json','marginal_ids.json','prior_admission_ids.json'):(site.output/'sequence-coverage/sources'/name).write_bytes((folder/'data'/name).read_bytes())
    old={k:status[k] for k in ('population','baseline_labels','previous_union','prior_admissions_preserved','marginal_new_labels','union_labels','new_labels','families','independent_term_positions','recurrence_noninitial_positions','source_identity')}
    old.update(remaining_labels=312427,archive=archive,edition='KCE-02');site.write('sequence-coverage/summary.json',json.dumps(old));return old
def build(site):
    # Build the old edition first. Its source URLs, summary and ZIP bytes remain
    # historical; only mutable current views are replaced below.
    legacy=legacy_exports(site)
    folder,s,models,sources,prior,marginal,union=load(site.root);archive=package(folder,site.output/ARCHIVE)
    from sequence_source_parser_audit import build as build_source_parser_audit
    parser_audit=build_source_parser_audit(site,[m for m in models if m['id'] in marginal])
    for name in ('STATUS.json','INPUT_SHA256.json','MANIFEST_SHA256.json'):
        target=site.output/'sequence-coverage/kce03'/name;target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes((folder/name).read_bytes())
    for name in ('models.jsonl','sources.jsonl','new_ids.json','union_covered_ids.json'):
        (site.output/'sequence-coverage/kce03'/name).write_bytes((folder/'data'/name).read_bytes())
    current=[]
    for r in models:
        source=sources[r['id']]
        current.append(dict(id=r['oeis_id'],name=source['name'],offset=str(r['offset']),terms=list(map(str,source['terms'])),family=r['family'],cohort='new' if r['id'] in marginal else 'prior',formula=r['source_clause']['body'],source_field=r['source_clause']['field'],source_sha256=r['source_sha256'],record_id=r['record_id'],parents=['A%06d'%v for v in r['parent_ids']],source_identity='CONDITIONAL',checked_terms=r['checked_terms']))
    site.write('sequence-coverage/records.json',json.dumps(current,ensure_ascii=True))
    site.write('sequence-coverage/membership.json',json.dumps(dict(covered=sorted(union),admissions=sorted(prior|marginal),marginal=sorted(marginal),population=s['population'],cohort_counts=dict(new=len(marginal),prior=len(prior)))))
    out=io.StringIO(newline='');w=csv.writer(out);w.writerow(['oeis_id','name','offset','family','cohort','source_identity','formula','source_sha256','exact_terms'])
    for r in current:w.writerow([r['id'],r['name'],r['offset'],r['family'],r['cohort'],r['source_identity'],r['formula'],r['source_sha256'],','.join(r['terms'])])
    site.write('sequence-coverage/records.csv',out.getvalue())
    summary=dict(edition='KCE-03',population=401918,baseline_labels=88646,previous_union=89491,prior_admissions_preserved=845,marginal_new_labels=133,admission_records=978,union_labels=89624,remaining_labels=312294,source_identity='CONDITIONAL',families=s['families'],new_independent_term_positions=s['independent_source_positions'],retained_prior_independent_term_positions=23601,archive=archive,predecessor_archive=legacy['archive'])
    summary['parser_audit']=parser_audit
    site.write('sequence-coverage/current-summary.json',json.dumps(summary))
    def shell(path,title,body):
        assets='<link rel="stylesheet" href="'+site.rel('assets/sequence-coverage.css',path)+'">'
        if path==PAGE:assets+='<script defer src="assets/sequence-coverage.js?v='+hashlib.sha256((site.root/'website/assets/sequence-coverage.js').read_bytes()).hexdigest()[:12]+'"></script>'
        site.page(path,title,assets+'<div class="seqcov">'+body+'</div>')
    cards=''.join('<div><strong>'+v+'</strong><span>'+label+'</span></div>' for v,label in [('89,624','labels in the accepted union'),('+133','labels in KCE-03'),(f'{89624/401918*100:.2f}%','of the fixed 401,918-label population'),('312,294','labels outside this union')])
    options=''.join('<option value="'+k+'">'+name+' ('+str(s['families'][k])+')</option>' for k,name in FAMILIES.items())
    records=[]
    for r,m in zip(current,models):
        certificate={k:v for k,v in m.items() if k not in ('source_clause','source_binding','source_origin')}
        records.append('<details class="cov-record" id="'+r['id']+'" data-family="'+r['family']+'" data-cohort="'+r['cohort']+'"><summary><strong>'+r['id']+'</strong> '+esc(r['name'])+' <span class="cov-tag">'+('New +133' if r['cohort']=='new' else 'Prior 845')+'</span></summary><div class="cov-record-body"><p>'+esc(FAMILIES[r['family']])+' · Offset '+r['offset']+' · '+str(r['checked_terms'])+' checked positions · Source identity: <strong>CONDITIONAL</strong></p><h3>Archived declaration</h3><pre>'+esc(r['formula'])+'</pre><p>Source field '+r['source_field']+'; <a href="https://oeis.org/'+r['id']+'">OEIS entry</a>. This is the archived version, with original attribution retained.</p><h3>Exact stored terms</h3><p class="cov-terms">'+esc(', '.join(r['terms']))+'</p><p>Parents: '+esc(', '.join(r['parents']) or 'None')+'. <a href="sequence-coverage/proofs.html">Construction proofs and evidence scope</a>.</p><details><summary>Model certificate and source hash</summary><pre>'+esc(json.dumps(certificate,indent=2))+'</pre></details><p><a href="#'+r['id']+'">Link to this record</a> · <a href="#coverage-records">Back to filters</a></p></div></details>')
    body='''<header><p class="cov-eyebrow">Komorebi P. · Integer sequence research</p><h1>Sequence coverage</h1><p class="cov-lead">Exact constructions from archived declarations. The latest extension adds guarded quadratic floors and ceilings, with full offsets and independently checked arithmetic.</p></header><div class="cov-stats">'''+cards+'''</div><section><h2>What the count means</h2><p>The original 88,646-label baseline, the 845 earlier admissions and 133 disjoint new labels form a union of <strong>89,624 distinct labels</strong>. The catalogue below contains all 978 admissions over the baseline. Existing records, source bindings and parent hypotheses are preserved.</p><p>The new construction proves total integer models for guarded principal quadratic surds. Their identification with OEIS sequences remains <strong>CONDITIONAL</strong>. Finite term matching checks implementation and conventions; it does not prove an all-index OEIS identity. Earlier baseline evidence grades are retained.</p></section>
<section id="evidence"><h2>Proofs, checks and source data</h2><p>KCE-03 checked 7,001 original source-AST positions independently, 9,446 signed-square floor inequalities and 656 domain obligations. Nine unit methods include 241,395 signed integer cases and 144 large near-square cases. All 133 source, offset, AST, guard, context and term mutations were rejected in their respective categories. The database binding covers 133 records and all 187 literal formula rows at those labels.</p><p>The interval checker imports no producer evaluator or normalizer. KPA-01 now independently reparses all 133 KCE-03 declarations and is required by the coverage build. <a href="sequence-coverage/parser-audit.html">Read the source parser audit and preserved legacy counterexamples</a>. Guard replay remains shared. Theorem review is same-agent self-review; no new Lean verification or historical novelty is claimed. Resource failures and prior setup attempts remain recorded in the packet.</p><ul><li><a href="sequence-coverage/proofs.html">Current construction proofs, historical proof excerpts and gaps</a></li><li><a download href="'''+ARCHIVE+'''">KCE-03: new records, proof, exact checker and hashes (ZIP)</a> · <a download href="'''+legacy['archive']['url']+'''">Preserved KCE-02 packet (845 earlier admissions)</a></li><li><a href="sequence-coverage/current-summary.json">Current summary and archive hashes</a> · <a href="sequence-coverage/summary.json">Historical KCE-02 summary</a></li><li><a download href="sequence-coverage/records.json">All 978 browser-safe records (integer terms are strings)</a> · <a download href="sequence-coverage/records.csv">CSV</a></li><li><a href="sequence-coverage/kce03/models.jsonl">133 new exact model records</a> · <a href="sequence-coverage/kce03/sources.jsonl">New verbatim source extracts</a> · <a href="sequence-coverage/kce03/union_covered_ids.json">Current full label union</a></li><li><a href="sequence-coverage/sources/models.jsonl">Preserved 845-model source export</a> · <a href="sequence-coverage/sources/sources.jsonl">Preserved earlier source extracts</a></li></ul><p>The original KCE-02 source URLs and raw payloads keep their historical contents. Its 23,601 independently checked positions are separate prior evidence. The upstream raw oeisdata-main.zip remains unavailable; the recovered database and projection are hash-pinned.</p><p>Archived names, terms and declarations: OEIS Foundation Inc., <a href="https://oeis.org/">OEIS</a>, <a href="https://creativecommons.org/licenses/by-sa/4.0/">CC BY-SA 4.0</a>. Individual attributions are retained. <a href="sequence-coverage/sources/OEIS_LICENSE.txt">License text</a>.</p></section>
<section id="membership" hidden><h2>Check a label against the full union</h2><form id="cov-member-form"><label for="cov-member">OEIS identifier</label><div class="cov-query"><input id="cov-member" placeholder="A017934" maxlength="7" pattern="[Aa]?[0-9]{1,6}" required><button>Check membership</button></div></form><p id="cov-member-status" role="status" aria-live="polite"></p></section>
<section id="coverage-records"><h2>Explore all 978 admissions</h2><p>All records remain readable without JavaScript. Open a declaration to inspect its exact terms, assumptions and source hash.</p><form id="cov-filter" hidden role="search"><label for="cov-query">Identifier, name, formula, parent or literal terms</label><input id="cov-query" type="search" maxlength="300" placeholder="Try sqrt or A017934"><div class="cov-filters"><label for="cov-family">Construction<select id="cov-family"><option value="">All constructions</option>'''+options+'''</select></label><label for="cov-cohort">Admission cohort<select id="cov-cohort"><option value="">All 978</option><option value="new">New 133</option><option value="prior">Prior 845</option></select></label><button type="reset">Clear filters</button></div></form><p id="cov-status" role="status" aria-live="polite">978 records. Open any record to inspect its source.</p><div id="cov-records">'''+''.join(records)+'''</div><p><a href="#coverage-records">Back to filters</a></p></section>'''
    shell(PAGE,'Sequence coverage',body)
    from sequence_hub import render_source
    proof='<h1>Sequence coverage: current proofs and gaps</h1><p><a href="../sequence-coverage.html">Back to current coverage</a></p><p>KCE-03 adds 133 labels. Historical KCE-02 and KCE-01 excerpts below retain their original counts and hypotheses.</p>'
    proof+='<p>KPA-01 now independently parses all 133 KCE-03 source declarations. <a href="parser-audit.html">Read the new audit, closed-substitution lemma and legacy END counterexamples</a>. The historical excerpts below retain their original parser-scope statements; the frozen parser is not a general input-consumption guarantee.</p>'
    for name in ('PROOFS.md','GAPS.md','inputs/KCE02_PROOFS.md','inputs/KCE01_PROOFS.md'):proof+=render_source((folder/name).read_text(encoding='utf-8'))
    shell('sequence-coverage/proofs.html','Sequence coverage proofs and gaps',proof)
    site.search.append(dict(title='Sequence coverage and source declarations',group='Collection',kind='Examples',url=PAGE,text='89,624 covered labels; 978 admissions including 133 new guarded quadratic floor and ceiling models; exact intervals, signed certificates and conditional source identity',work_ids=[]))
    return summary
