"""Theorem O reader, exact worker calculator and portable mathematical sources."""
import hashlib,io,json
from html import escape
from pathlib import Path
from zipfile import ZipFile,ZipInfo,ZIP_DEFLATED
from sequence_math_reading import mathematical_reading_fragment

BASE='research/sequence-closed-forms/'
FILES=['tools/sequence_quadratic_orders.py','tools/verify_sequence_quadratic_orders.py',
 BASE+'QUADRATIC_MINIMAL_ORDERS.md',BASE+'QUADRATIC_MINIMAL_ORDERS_REVIEW.md',
 BASE+'QUADRATIC_MINIMAL_ORDERS_REPRODUCE.md',
 BASE+'final-edition/v1.0/proof-sources/SHARP_QUADRATIC.md',
 BASE+'final-edition/v1.0/proof-sources/EXCEPTIONAL_ORDERS.md',
 'verification/sequence-library/quadratic-orders/certificate.json']
ASSETS=['sequence-quadratic-orders-core.mjs','sequence-quadratic-orders-worker.mjs',
        'sequence-quadratic-orders.mjs','sequence-quadratic-orders.css']
FILES+=['website/assets/'+name for name in ASSETS]
README='''Quadratic Hankel minimal orders: Theorem O.
Read research/sequence-closed-forms/QUADRATIC_MINIMAL_ORDERS.md and its REVIEW/REPRODUCE companions.
Python3.10+ standard library:
python -B tools/sequence_quadratic_orders.py --a 0 --b 3 --c 2
python -B tools/verify_sequence_quadratic_orders.py --output checks/result.json
The optional --audit-sympy flag requires SymPy; it is not required for default replay.
Browser worker source is included. The mathematical proof depends on the retained written Theorem K.
Review provenance: project self-review. No historical novelty or independent-review claim.
'''

def package(root):
    payload={name:(Path(root)/name).read_text(encoding='utf-8').encode('utf-8') for name in FILES}
    payload['README.txt']=README.encode()
    buffer=io.BytesIO()
    with ZipFile(buffer,'w',ZIP_DEFLATED) as bundle:
        for name,raw in payload.items():
            info=ZipInfo(name,date_time=(2026,11,29,0,0,0));info.create_system=3;info.compress_type=ZIP_DEFLATED;info.external_attr=0o100644<<16
            bundle.writestr(info,raw)
    raw=buffer.getvalue()
    return raw,{'sha256':hashlib.sha256(raw).hexdigest(),'members':len(payload),
      'files':{name:hashlib.sha256(data).hexdigest() for name,data in payload.items()}}

def build(site):
    from sequence_hankel_reading import quadratic_text,typeset_prose
    archive,receipt=package(site.root)
    target=site.output/'assets/sequence-quadratic-order-source.zip';target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes(archive)
    site.write('assets/sequence-quadratic-order-source.json',json.dumps(receipt,indent=2)+'\n')
    for suffix,name in [('proof','QUADRATIC_MINIMAL_ORDERS.md'),('review','QUADRATIC_MINIMAL_ORDERS_REVIEW.md'),('reproduce','QUADRATIC_MINIMAL_ORDERS_REPRODUCE.md')]:
        site.write('assets/sequence-quadratic-order-'+suffix+'.md',quadratic_text(site.root) if suffix=='proof' else (site.root/(BASE+name)).read_text(encoding='utf-8'))
    for name in ASSETS:site.write('assets/'+name,(site.root/'website/assets'/name).read_text(encoding='utf-8'))
    version=hashlib.sha256(b''.join((site.root/'website/assets'/name).read_bytes() for name in ASSETS)).hexdigest()[:12]
    source=(site.root/(BASE+'QUADRATIC_MINIMAL_ORDERS.md')).read_text(encoding='utf-8')
    proof=mathematical_reading_fragment(typeset_prose(quadratic_text(site.root)),include_outline=True,id_prefix='quadratic-proof-')
    certificate=json.loads((site.root/'verification/sequence-library/quadratic-orders/certificate.json').read_text())
    assert hashlib.sha256(source.encode()).hexdigest()==certificate['proof_sha256']
    presets=[('Zero',('0','0','0')),('Order 7',('0','0','1')),('Order 3',('0','1','0')),('Collision 15',('0','3','2')),('Order 21',('0','1','1')),('Generic 63',('1','1','1'))]
    buttons=''.join('<button type="button" disabled data-sqo-parameters="'+escape(json.dumps(values),quote=True)+'">'+escape(label)+'</button>' for label,values in presets)
    fields=''.join('<label for="sqo-'+n+'">'+n+'<input id="sqo-'+n+'" name="'+n+'" value="'+v+'" required autocomplete="off" spellcheck="false"></label>' for n,v in [('a','0'),('b','3'),('c','2')])
    rows=''.join('<tr><th scope="row">'+escape(', '.join(e['parameters']))+'</th><td>'+str(e['order'])+'</td><td>'+str(e['recurrence_starts_at'])+'</td></tr>' for e in certificate['examples'])
    body=(f'<link rel="stylesheet" href="assets/sequence-final-edition.css?v={hashlib.sha256((site.root/"website/assets/sequence-final-edition.css").read_bytes()).hexdigest()[:12]}">'
      f'<link rel="stylesheet" href="assets/sequence-quadratic-orders.css?v={version}">'
      '<article class="sf-paper sqo-proof"><p><a href="sequence-hankel-final.html">Hankel determinants</a> / Quadratic weights</p>'
      '<h1>Exact orders for quadratic Hankel determinants</h1>'
      '<p>Find the exact minimal recurrence order for a quadratic weighted central-binomial Hankel sequence. Start with a worked example or enter rational coefficients below, then follow the proof of Theorem O.</p>'
      '<nav class="sf-downloads" aria-label="Quadratic research sources"><a href="assets/sequence-quadratic-order-source.zip" download>Download sources</a><a href="assets/sequence-quadratic-order-proof.md" download>Proof source</a><a href="assets/sequence-quadratic-order-review.md" download>Review record</a><a href="sequence-hankel-final.html">Read the complete paper</a></nav>'
      '<section class="sqo-calculator" id="quadratic-calculator"><h2>Calculate the minimal order</h2>'
      r'<p class="arithmatex">\(P(m)=a+bm+cm(m-1)\)</p>'
      '<p>Enter integers, fractions or finite decimals, using up to 32 digits per coefficient. Calculations use exact rational arithmetic.</p>'
      '<form id="sqo-form"><fieldset class="sqo-fields" disabled><legend>Quadratic weight coefficients</legend>'
      +fields+'</fieldset><button type="submit" disabled>Calculate exact order</button></form>'
      '<div aria-label="Worked quadratic presets">'+buttons+'</div><p id="sqo-status" role="status" aria-live="polite">The exact calculator is loading.</p>'
      '<noscript><p>The worked examples and complete proof below remain available without JavaScript. The source package includes the Python classifier.</p></noscript>'
      '<div id="sqo-result" hidden><p>Minimal eventual order: <strong class="sqo-order-value" id="sqo-order"></strong>.</p><p>Defining determinants W0 through W7:</p><pre id="sqo-terms" tabindex="0" aria-label="First eight exact determinants"></pre>'
      '<details><summary>Exact recurrence coefficients</summary><pre id="sqo-details" tabindex="0"></pre></details>'
      '<a id="sqo-download" download="quadratic-order.json" hidden>Download exact recurrence and generating function</a></div></section>'
      '<section id="quadratic-worked-examples"><h2>Worked orders</h2><div class="sar-scroll" tabindex="0" role="region" aria-label="Scrollable quadratic worked examples"><table><thead><tr><th scope="col">a, b, c</th><th scope="col">Minimal order</th><th scope="col">Starts at N</th></tr></thead><tbody>'+rows+'</tbody></table></div></section>'
      '<p class="sqo-scope">Theorem K supplies the uniform recurrence. Theorem O reduces its generating function to obtain the minimal order. The proof covers every quadratic weight; the calculator evaluates rational inputs.</p>'
      '<section id="quadratic-order-proof">'+proof+'</section>'
      '<p><a href="assets/sequence-quadratic-order-reproduce.md">Reproduction instructions</a> · <a href="sequence-hankel-compression.html">Mixed-family proof and explorer</a></p><p><small>Mathematical review: project self-review.</small></p></article>'
      f'<script type="module" src="assets/sequence-quadratic-orders.mjs?v={version}"></script>')
    site.page('sequence-quadratic-orders.html','Exact quadratic Hankel orders',body)
    site.search.append(dict(title='Exact quadratic Hankel orders: Theorem O',group='Collection',url='sequence-quadratic-orders.html',kind='Mathematical derivations',work_ids=[],text='quadratic weights minimal recurrence orders degree63 exact gcd a zero boundary 0 3 7 15 21 collision calculator proof'))
    return receipt
