"""Assemble and publish the continuous Hankel paper from retained proof inputs."""
import argparse,hashlib,json,re,shutil
from pathlib import Path
from sequence_final_edition import assemble as retained_assembly, math_fragments
from sequence_math_reading import mathematical_reading_fragment

READING=Path('research/sequence-closed-forms/reading')
QUADRATIC=Path('research/sequence-closed-forms/QUADRATIC_MINIMAL_ORDERS.md')
TITLE='Weighted central-binomial Hankel determinants'
PROSE_EDITS=[
    ('The previously certified specialization','The specialization'),
    ('Minimality at every specialization is not claimed.','Theorem O determines the minimal order at each specialization.'),
    ('published order-112 example','order-112 specialization'),
    ('new formula and actual determinant values','uniform formula and actual determinant values'),
    ('the exploratory symbolic\ncalculation','the symbolic\ncalculation'),
    ('the previously published\n','the cubic\n'),
    ('Universal coverage follows\nthe collision','Universal coverage follows from\nthe collision'),
    (' Review remains project self-review; historical novelty,\nindependent review and Lean formalization are unassessed.',''),
]
def digest(raw):return hashlib.sha256(raw).hexdigest()
def text(root,path):return (Path(root)/path).read_text(encoding='utf-8')

PROSE_MATH={
    'Gamma(S)^7 W_N=0':r'\Gamma(S)^7 W_N=0',
    'D(z) sum(W_j z^j)':r'D(z)\sum_j W_j z^j',
    'product_i (X-lambda_i)^(deg(p_i)+1)':r'\prod_i (X-\lambda_i)^{\deg(p_i)+1}',
    'sum_i p_i(N) lambda_i^N':r'\sum_i p_i(N)\lambda_i^N',
    'Gamma(X)':r'\Gamma(X)','z^(N+63)':r'z^{N+63}',
    'D(0)=H(0)=1':'D(0)=H(0)=1','C=gcd(D,H)':r'C=\gcd(D,H)',
    'C(0)=1':'C(0)=1','H/D=U/V':'H/D=U/V','E(0)=1':'E(0)=1',
    'e>=deg(V)':r'e\ge\deg V','deg(U)<=deg(V)':r'\deg U\le\deg V',
    'deg(V)':r'\deg V','D_i':'D_i','N>=1':r'N\ge1',
    'lambda_i':r'\lambda_i','lambda!=mu':r'\lambda\ne\mu',
    'S-lambda':r'S-\lambda','S-mu':r'S-\mu',
    'lambda*z^2, lambda, lambda*z^(-2)':r'\lambda z^2,\lambda,\lambda z^{-2}',
    'a*c!=0':r'ac\ne0','b!=0':r'b\ne0','c!=0':r'c\ne0',
}

def typeset_prose(source):
    """Typeset existing ASCII expressions; retained TeX is copied verbatim."""
    expression=re.compile(r'(?<![A-Za-z0-9_])(?:'+'|'.join(re.escape(k) for k in sorted(PROSE_MATH,key=len,reverse=True))+r')(?![A-Za-z0-9_])')
    parts=re.split(r'(\\\[.*?\\\]|\\\(.*?\\\))',source,flags=re.S)
    for i in range(0,len(parts),2):parts[i]=expression.sub(lambda m:r'\('+PROSE_MATH[m[0]]+r'\)',parts[i])
    return ''.join(parts)

def quadratic_text(root):
    source=text(root,QUADRATIC)
    body=source[source.index('## 1.'):]
    body=body.replace(' Final edition 1.0 is preserved unchanged.','')
    return '# Exact minimal orders for quadratic weights\n\n'+body

def assemble(root):
    retained,_=retained_assembly(root)
    proofs=retained[retained.index('## 2.'):retained.index('## 6.')].strip()
    # These references point to the paper's certificate and scope sections.
    proofs=re.sub(r'([Ss]ection) ([67])',lambda m:m[1]+' '+{'6':'7','7':'8'}[m[2]],proofs)
    for before,after in PROSE_EDITS:
        assert proofs.count(before)==1,before
        proofs=proofs.replace(before,after)
    original=text(root,QUADRATIC);quad=quadratic_text(root).split('\n\n',1)[1]
    quad=re.sub(r'(?<!sub)([Ss])ection ([1-5])',lambda m:('Subsection' if m[1]=='S' else 'subsection')+' O.'+m[2],quad)
    quad=re.sub(r'^## ([1-5])\. (.+)$',r'### O.\1. \2',quad,flags=re.M)
    quad=re.sub(r'^### (3\.[1-5])\. (.+)$',r'#### O.\1. \2',quad,flags=re.M)
    quad=quad.replace('The pinned uniform polynomial and scope','The uniform polynomial and scope')
    quad=quad.replace('This note relies on the written all-parameter proof of Theorem K. Finite\nchecks below validate its implementation and selected algebraic leaves;\nthey do not replace that dependency or establish historical novelty.',
                      'Theorem K supplies the all-parameter recurrence used here. The exact\nimplementation checks and reproduction commands appear in section 7.')
    assert math_fragments(proofs)==math_fragments(retained[retained.index('## 2.'):retained.index('## 6.')])
    assert math_fragments(quad)==math_fragments(original)
    paper='\n\n'.join([text(root,READING/'FRONT_MATTER.md').strip(),proofs,
        '## 6. Exact orders for quadratic weights\n\n'+quad.strip(),text(root,READING/'END_MATTER.md').strip()])+'\n'
    assert not re.search(r'\b(?:edition|version(?:ed)?|checkpoint)\b',paper,re.I)
    report={'title':TITLE,'paper_sha256':digest(paper.encode()),'mathematical_token_changes':0,
        'retained_proof_math_sha256':digest(json.dumps(math_fragments(proofs)).encode()),
        'quadratic_proof_math_sha256':digest(json.dumps(math_fragments(quad)).encode()),
        'inputs':{str(p).replace(chr(92),'/'):digest(text(root,p).encode()) for p in [READING/'FRONT_MATTER.md',READING/'END_MATTER.md',QUADRATIC]},
        'editorial_scope':['continuous K-O reading order','updated abstract, result table and scope','resolved cross-references','removed publication-history prose'],
        'prose_edits':[{'before':a,'after':b} for a,b in PROSE_EDITS],
        'review':'copyediting and project self-review; no new proof audit'}
    return paper,report

def fragment(root):
    paper,report=assemble(root)
    assert paper==text(root,READING/'PAPER.md')
    start=paper.index('## 6.');end=paper.index('## 7.')
    rendered=paper[:start]+typeset_prose(paper[start:end])+paper[end:]
    content=mathematical_reading_fragment(rendered,include_outline=True,id_prefix='final-')
    content=content.replace('<h2 id="final-7-certificates-and-reproduction"','<span id="final-6-certificates-and-reproduction"></span><h2 id="final-7-certificates-and-reproduction"')
    content=content.replace('<h2 id="final-8-scope-and-review"','<span id="final-7-scope-of-the-final-edition"></span><h2 id="final-8-scope-and-review"')
    return content,report

def print_html(root,mathjax_url):
    from sequence_final_edition import print_html as retained_print,paper_fragment
    result=retained_print(root,mathjax_url)
    result=result.replace(paper_fragment(root)[0],fragment(root)[0])
    return re.sub(r'<title>.*?</title>','<title>'+TITLE+'</title>',result,count=1)

def verify_artifacts(root):
    _,assembly=assemble(root);receipt=json.loads(text(root,READING/'ARTIFACTS.json'))
    assert receipt['paper_sha256']==assembly['paper_sha256']
    for name,expected in receipt['files'].items():
        raw=(Path(root)/READING/name).read_bytes() if name.endswith('.pdf') else text(root,READING/name).encode()
        assert digest(raw)==expected,name
    for name,expected in receipt['source_inputs'].items():assert digest(text(root,name).encode())==expected,name
    assert receipt['math_errors']==0 and receipt['offline_automatic_requests']==0
    return receipt

def build(site):
    receipt=verify_artifacts(site.root);content,_=fragment(site.root)
    for source,target in [('PAPER.pdf','weighted-central-binomial-hankel.pdf'),('PAPER.html','weighted-central-binomial-hankel.html'),('PAPER.md','weighted-central-binomial-hankel.md')]:
        shutil.copyfile(site.root/READING/source,site.output/'assets'/target)
    site.write('assets/weighted-central-binomial-hankel.json',json.dumps(receipt,indent=2)+'\n')
    css='assets/sequence-final-edition.css?v='+digest((site.root/'website/assets/sequence-final-edition.css').read_bytes())[:12]
    body=('<link rel="stylesheet" href="'+css+'"><article class="sf-paper" id="hankel-paper">'
        '<p><a href="sequence-library.html#sequence-proof-path">Sequence Library</a> / Hankel determinants</p>'
        '<h1>'+TITLE+'</h1><nav class="sf-downloads" aria-label="Paper downloads">'
        '<a href="assets/weighted-central-binomial-hankel.pdf">Read PDF</a>'
        '<a href="assets/weighted-central-binomial-hankel.html" download>Standalone HTML</a>'
        '<a href="assets/sequence-formula-source.zip" download>Reproducible sources</a>'
        '<a href="#final-1-results-conventions-and-reading-guide">Reading guide</a></nav>'+content+'</article>')
    site.page('sequence-hankel-final.html',TITLE,body)
    site.search.append(dict(title=TITLE,group='Collection',url='sequence-hankel-final.html',kind='Mathematical derivations',work_ids=[],text='Theorems K L M N O uniform bounds 63 112 exact quadratic and mixed linear minimal recurrence orders proofs calculators PDF'))
    return receipt

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--root',type=Path,default=Path(__file__).resolve().parents[1]);p.add_argument('--write',action='store_true');p.add_argument('--print-html',type=Path);p.add_argument('--mathjax-url');a=p.parse_args()
    paper,report=assemble(a.root)
    if a.write:
        (a.root/READING/'PAPER.md').write_text(paper,encoding='utf-8',newline='\n')
        (a.root/READING/'ASSEMBLY.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8',newline='\n')
    else:assert paper==text(a.root,READING/'PAPER.md')
    if a.print_html:
        assert a.mathjax_url;a.print_html.write_text(print_html(a.root,a.mathjax_url),encoding='utf-8',newline='\n')
    print(json.dumps(report))
if __name__=='__main__':main()
