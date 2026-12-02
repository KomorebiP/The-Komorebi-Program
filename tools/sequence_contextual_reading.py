"""Deliver audited contextual source leads in the existing reader. Komorebi P."""
from pathlib import Path
from html import escape as e
import hashlib,json

EDITION='research/sequence-contextual-formulas-2026-12-01'
def load(root):
    folder=Path(root)/EDITION;manifest=json.loads((folder/'DATA_SHA256.json').read_bytes())
    for name,pin in manifest['files'].items():
        raw=(folder/name).read_bytes()
        if len(raw)!=pin['bytes'] or hashlib.sha256(raw).hexdigest()!=pin['sha256']:raise ValueError('Contextual edition hash mismatch: '+name)
    return [json.loads(line) for line in (folder/'data/candidates.jsonl').read_text(encoding='utf-8').splitlines()]

def build(site):
    rows=load(site.root)
    owners=[json.loads(line) for line in (Path(site.root)/EDITION/'data/sources.jsonl').read_text(encoding='utf-8').splitlines()]
    dataset=dict(source_names={r['id']:r['name'] for r in owners},schema=1,edition='SFA-08',records=rows,source_identity='CONDITIONAL',new_oeis_admissions=0,license='OEIS source material: CC BY-SA 4.0, OEIS Foundation Inc. and contributors. Derived implementation: Komorebi P.')
    site.write('assets/sequence-contextual-formulas.json',json.dumps(dataset,ensure_ascii=False,separators=(',',':'))+'\n')
    parts=['<h1>Checked contextual formulas</h1><p><a href="sequence-library.html">Open the unified Sequence Library</a>. These source leads also appear within each selected sequence. This static index supports reading without JavaScript.</p><p>839 declarations on 826 labels; 666 generating-function certificates for parsed expressions. Finite source agreement does not establish an infinite OEIS identity. All external identifications remain CONDITIONAL.</p><p>Source material: OEIS Foundation Inc. and contributors, <a href="https://oeis.org/wiki/The_OEIS_End-User_License_Agreement">CC BY-SA 4.0</a>. Parsing and derived certificates: Komorebi P.</p>']
    for r in rows:
        d=r['parsed']['domain'];parts+=['<details id="'+e(r['record_id'],quote=True)+'"><summary>'+e(r['oeis_id'])+' · n ≥ '+e(d['first_index'])+(' · derived model' if r.get('model') else '')+'</summary><p><a href="sequence-library.html?model='+r['oeis_id']+'">Read this sequence</a>. Archived offset '+e(d['archived_offset'])+(' · tail only' if d['tail_only'] else '')+'.</p><pre>'+e(r['parsed']['math_source'])+'</pre><p>'+str(r['checked_terms'])+' exact values checked from n='+e(r['window']['offset'])+'. OEIS identity CONDITIONAL.</p>']
        if r.get('model'):
            m=r['model'];parts+=['<details><summary>Exact model for the parsed expression</summary><p>b(m)=f('+e(m['first_index'])+'+m), m ≥ 0. B(x)=P(x)/Q(x). Coefficients are ascending.</p><pre>P = '+e(', '.join(m['p']))+'\nQ = '+e(', '.join(m['q']))+'\nInitial b = '+e(', '.join(m['seeds']))+'</pre><p>Σ(j=0..'+str(m['order'])+') q[j] b(m−j)=0 for m ≥ '+str(m['order'])+'.</p></details>']
        parts+=['<details><summary>Connected source and attribution</summary><pre>'+e('\n'.join(x['body'] for x in r['source_lines']))+'</pre><p>Source record SHA-256 '+e(r['source_record_sha256'])+'</p><a href="'+e(r['source_url'],quote=True)+'">OEIS source</a></details></details>']
    site.page('sequence-contextual-formulas.html','Checked contextual formulas','<style>.contextual-static details{margin:.7rem 0;padding:.5rem;border:1px solid var(--line,#aaa)}.contextual-static pre{white-space:pre-wrap;overflow-wrap:anywhere}</style><div class="contextual-static">'+''.join(parts)+'</div>')
    return dict(records=len(rows),labels=len({r['oeis_id'] for r in rows}),certified_models=sum('model' in r for r in rows))
