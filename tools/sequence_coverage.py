"""Publish the hash-bound restored-source coverage edition. Author: Komorebi P."""
import argparse,csv,hashlib,html,io,json,re,shutil,zipfile
from pathlib import Path
import markdown

EDITION='research/sequence-coverage-2026-11-28'
PAGE='sequence-coverage.html'
ARCHIVE='downloads/komorebi-restored-source-coverage-kce02.zip'
FAMILIES={'total_integer_expression':'Integer expressions and finite sums','causal_integer_recurrence':'Causal integer recurrences','integral_Hurwitz_series':'Integral exponential generating functions','acyclic_source_expression':'Expressions with parent sequences','rational_source_normalization':'Rational ordinary generating functions'}
esc=lambda x:html.escape(str(x),quote=True)
def sha(raw):return hashlib.sha256(raw).hexdigest()
def read_rows(p):return [json.loads(v) for v in p.read_text(encoding='utf-8').splitlines()]

def load(root):
    folder=root/EDITION
    manifest=json.loads((folder/'MANIFEST_SHA256.json').read_bytes())
    for row in manifest['files']:
        name=row['path'];target=(folder/name).resolve()
        if not target.is_relative_to(folder.resolve()) or not target.is_file():raise ValueError('Unsafe coverage inventory path: '+name)
        raw=target.read_bytes()
        if len(raw)!=row['size_bytes'] or sha(raw)!=row['sha256']:raise ValueError('Coverage snapshot changed: '+name)
    s=json.loads((folder/'STATUS.json').read_bytes())
    data=folder/'data'
    models=read_rows(data/'models.jsonl');sources={r['id']:r for r in read_rows(data/'sources.jsonl')}
    baseline=set(json.loads((data/'baseline_covered_ids.json').read_bytes()))
    prior=set(json.loads((data/'prior_admission_ids.json').read_bytes()))
    marginal=set(json.loads((data/'marginal_ids.json').read_bytes()))
    union=set(json.loads((data/'union_covered_ids.json').read_bytes()))
    ids={r['id'] for r in models}
    assert len(ids)==len(models)==845 and len(baseline)==88646 and len(prior)==128 and len(marginal)==717
    assert ids==set(sources)==prior|marginal and not prior&marginal and not baseline&ids
    assert union==baseline|ids and len(union)==89491
    assert all(r['evidence_status']=='CONDITIONAL' for r in models)
    return folder,s,models,sources,prior,marginal,union

def package(folder,target):
    target.parent.mkdir(parents=True,exist_ok=True)
    with zipfile.ZipFile(target,'w',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for p in sorted(folder.rglob('*')):
            if p.is_file() and '__pycache__' not in p.parts and p.suffix!='.pyc':
                info=zipfile.ZipInfo('Komorebi_Restored_Source_Coverage_KCE02/'+p.relative_to(folder).as_posix(),date_time=(2026,11,28,0,0,0))
                info.compress_type=zipfile.ZIP_DEFLATED;z.writestr(info,p.read_bytes())
    return {'url':ARCHIVE,'sha256':sha(target.read_bytes()),'bytes':target.stat().st_size}

def build(site):
    folder,s,models,sources,prior,marginal,union=load(site.root)
    archive=package(folder,site.output/ARCHIVE)
    proofpage='sequence-coverage/proofs.html'
    for name in ('STATUS.json','INPUT_SHA256.json','MANIFEST_SHA256.json','OEIS_LICENSE.txt'):
        target=site.output/'sequence-coverage/sources'/name;target.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(folder/name,target)
    for name in ('models.jsonl','sources.jsonl','parents.jsonl','union_covered_ids.json','marginal_ids.json','prior_admission_ids.json'):
        shutil.copyfile(folder/'data'/name,site.output/'sequence-coverage/sources'/name)
    # All browser-facing integers are strings, avoiding JavaScript precision loss.
    rows=[]
    for r in models:
        source=sources[r['id']]
        rows.append(dict(id=r['oeis_id'],name=source['name'],offset=str(r['offset']),terms=[str(t) for t in source['terms']],family=r['family'],cohort='new' if r['id'] in marginal else 'prior',formula=r['source_clause']['body'],source_field=r['source_clause']['field'],source_sha256=r['source_sha256'],record_id=r['record_id'],parents=['A%06d'%v for v in r['parent_ids']],source_identity='CONDITIONAL',checked_terms=r['checked_terms']))
    site.write('sequence-coverage/records.json',json.dumps(rows,ensure_ascii=True))
    site.write('sequence-coverage/membership.json',json.dumps({'covered':sorted(union),'admissions':sorted(prior|marginal),'marginal':sorted(marginal),'population':s['population']}))
    out=io.StringIO(newline='');w=csv.writer(out);w.writerow(['oeis_id','name','offset','family','cohort','source_identity','formula','source_sha256','exact_terms'])
    for r in rows:w.writerow([r['id'],r['name'],r['offset'],r['family'],r['cohort'],r['source_identity'],r['formula'],r['source_sha256'],','.join(r['terms'])])
    site.write('sequence-coverage/records.csv',out.getvalue())
    summary={k:s[k] for k in ('population','baseline_labels','previous_union','prior_admissions_preserved','marginal_new_labels','union_labels','new_labels','families','independent_term_positions','recurrence_noninitial_positions','source_identity')}
    summary.update(remaining_labels=s['population']-s['union_labels'],archive=archive,edition='KCE-02')
    site.write('sequence-coverage/summary.json',json.dumps(summary))
    def shell(path,title,body):
        rel=lambda v:site.rel(v,path)
        assets='<link rel="stylesheet" href="'+rel('assets/sequence-coverage.css')+'">'
        if path==PAGE:assets+='<script defer src="'+rel('assets/sequence-coverage.js')+'"></script>'
        site.page(path,title,assets+'<div class="seqcov">'+body+'</div>')
    cards=''.join('<div><strong>'+value+'</strong><span>'+label+'</span></div>' for value,label in [('89,491','labels in the accepted union'),('+717','labels in this continuation'),('22.27%','of the fixed 401,918-label population'),('312,427','labels outside this union')])
    families=''.join('<option value="'+k+'">'+v+' ('+str(s['families'][k])+')</option>' for k,v in FAMILIES.items())
    articles=[]
    for r in rows:
        cert=next(v for v in models if v['oeis_id']==r['id'])
        certificate={k:v for k,v in cert.items() if k not in ('source_clause','source_binding','source_origin')}
        parents=', '.join(r['parents']) or 'None'
        articles.append('<details class="cov-record" id="'+r['id']+'" data-family="'+r['family']+'" data-cohort="'+r['cohort']+'"><summary><strong>'+r['id']+'</strong> '+esc(r['name'])+' <span class="cov-tag">'+('New +717' if r['cohort']=='new' else 'Prior 128')+'</span></summary><div class="cov-record-body"><p>'+esc(FAMILIES[r['family']])+' · Offset '+r['offset']+' · '+str(r['checked_terms'])+' checked positions · Source identity: <strong>CONDITIONAL</strong></p><h3>Archived declaration</h3><pre>'+esc(r['formula'])+'</pre><p>Source field '+r['source_field']+'; <a href="https://oeis.org/'+r['id']+'">OEIS entry</a>. The archive is the version used here.</p><h3>Exact stored terms</h3><p class="cov-terms">'+esc(', '.join(r['terms']))+'</p><p>Parents: '+esc(parents)+'. See <a href="'+proofpage+'">construction proofs and evidence scope</a>.</p><details><summary>Model certificate and source hash</summary><pre>'+esc(json.dumps(certificate,indent=2))+'</pre></details><p><a href="#'+r['id']+'">Link to this record</a> · <a href="#coverage-records">Back to filters</a></p></div></details>')
    body='''<header><p class="cov-eyebrow">Komorebi P. · Integer sequence research</p><h1>Sequence coverage</h1><p class="cov-lead">From archived declarations to guarded integer models. Browse the formulas, inspect their assumptions, and trace the exact label union.</p></header><div class="cov-stats">'''+cards+'''</div><section><h2>What the count means</h2><p>The original 88,646-label baseline, the prior 128 admissions and 717 new labels form a union of <strong>89,491 distinct labels</strong>. The 17 recovered parent definitions are already in the baseline. Restored source windows are not counted as covered labels.</p><p>The 845 admissions below have exact mathematical constructions under their recorded hypotheses. Their attachment to OEIS declarations remains <strong>CONDITIONAL</strong>. Finite term comparisons check implementation and convention; they do not prove the source identity at every index. The inherited baseline retains its earlier evidence grades.</p><p>This coverage census and the <a href="sequence-library.html">curated sequence library</a> have different scopes and counts.</p></section>
<section id="evidence"><h2>Proofs, checks and source data</h2><p>The extension proves a sufficient affine guard for sums ending at floor((n+c)/d). It also restores 17 elementary parent definitions and audits source warning scopes, excluding four pilot candidates under conjecture headings.</p><p>The final run passed 12 unit methods and matched 23,601 term positions, including 2,044 noninitial recurrence positions. All 845 formula mutations and 845 offset mutations were rejected. Arithmetic uses a separate implementation; certificate replay shares the source parser. Proof review is same-agent adversarial self-review. No Lean kernel verification is claimed.</p><ul><li><a href="'''+proofpage+'''">Read the construction proofs and remaining gaps</a></li><li><a download href="'''+ARCHIVE+'''">Download code, accepted records, proofs and checks (ZIP, 3.1 MB)</a></li><li><a download href="sequence-coverage/records.json">Browser-safe JSON (integer terms are strings)</a> · <a download href="sequence-coverage/records.csv">CSV</a> · <a href="sequence-coverage/summary.json">Summary and archive hash</a></li><li><a href="sequence-coverage/sources/models.jsonl">Original exact model records</a> · <a href="sequence-coverage/sources/sources.jsonl">Verbatim archived source extracts</a> · <a href="sequence-coverage/sources/union_covered_ids.json">Full covered-label union</a></li></ul><details><summary>Provenance and reproducibility</summary><p>Edition KCE-02; fixed source population 401,918. The recovered Stage 22 database is bound to SHA-256 <code>90a2d5253b0a4e7992675b3959fc1c7c7a4e8bec4f995facd94cb0487859a532</code>. The ZIP supports the accepted-record audit; full discovery also requires the separately pinned predecessor and recovered inputs. The upstream raw oeisdata-main.zip remains unavailable.</p><p><a href="sequence-coverage/sources/INPUT_SHA256.json">Discovery input hashes</a> · <a href="sequence-coverage/sources/MANIFEST_SHA256.json">Packet file hashes</a> · <a href="sequence-coverage/sources/STATUS.json">Detailed verification scope</a></p><p>Archived names, terms and formulas: OEIS Foundation Inc., <a href="https://oeis.org/">OEIS</a>, <a href="https://creativecommons.org/licenses/by-sa/4.0/">CC BY-SA 4.0</a>. Individual formula attributions are preserved. <a href="sequence-coverage/sources/OEIS_LICENSE.txt">License text</a>.</p></details></section>
<section id="membership" hidden><h2>Check a label against the full union</h2><form id="cov-member-form"><label for="cov-member">OEIS identifier</label><div class="cov-query"><input id="cov-member" placeholder="A000045" maxlength="7" pattern="[Aa]?[0-9]{1,6}" required><button>Check membership</button></div></form><p id="cov-member-status" role="status" aria-live="polite"></p></section>
<section id="coverage-records"><h2>Explore all 845 admissions</h2><p>Each record retains its offset, whole source clause, exact terms, parents and certificate. All records remain readable without JavaScript.</p><form id="cov-filter" hidden role="search"><label for="cov-query">Identifier, name, formula, parent or literal terms</label><input id="cov-query" type="search" placeholder="Try A000045 or binomial" maxlength="300"><div class="cov-filters"><label for="cov-family">Construction<select id="cov-family"><option value="">All constructions</option>'''+families+'''</select></label><label for="cov-cohort">Admission cohort<select id="cov-cohort"><option value="">All 845</option><option value="new">New 717</option><option value="prior">Prior 128</option></select></label><button type="reset">Clear filters</button></div></form><p id="cov-status" role="status" aria-live="polite">845 records. Open any record to inspect its source.</p><div id="cov-records">'''+''.join(articles)+'''</div><p><a href="#coverage-records">Back to filters</a></p></section>'''
    shell(PAGE,'Sequence coverage',body)
    proofs='<h1>Sequence coverage proofs and gaps</h1><p><a href="../'+PAGE+'">Back to sequence coverage</a></p>'
    for name in ('PROOFS.md','GAPS.md','inputs/KCE01_PROOFS.md'):
        rendered=markdown.markdown((folder/name).read_text(encoding='utf-8'),extensions=['fenced_code','tables'])
        rendered=re.sub(r'<(/?)h([1-6])([^>]*)>',lambda m:'<'+m[1]+'h'+str(min(6,int(m[2])+1))+m[3]+'>',rendered)
        proofs+='<article>'+rendered+'</article>'
    shell(proofpage,'Sequence coverage proofs and gaps',proofs)
    site.search.append(dict(title='Sequence coverage and source declarations',group='Collection',kind='Examples',url=PAGE,text='89,491 labels; 717 new conditional source bindings; guarded finite sums, causal recurrences, generating functions and exact source records',work_ids=[]))
    return summary

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--root',type=Path,default=Path(__file__).resolve().parents[1]);p.add_argument('--preview',type=Path,required=True);a=p.parse_args()
    from graph_formula_atlas import PreviewSite
    assets=a.preview/'assets';assets.mkdir(parents=True,exist_ok=True)
    for n in ('sequence-coverage.css','sequence-coverage.js'):shutil.copyfile(a.root/'website/assets'/n,assets/n)
    print(json.dumps(build(PreviewSite(a.root,a.preview)),indent=2))
