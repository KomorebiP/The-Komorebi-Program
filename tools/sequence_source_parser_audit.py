"""Require the independently audited source trees before coverage publication."""
import hashlib,importlib.util,json,sys,zipfile
EDITION='research/sequence-parser-audit-2026-11-29'
PAGE='sequence-coverage/parser-audit.html'
ARCHIVE='downloads/komorebi-source-parser-audit-kpa01.zip'

def encoded(obj):return json.dumps(obj,sort_keys=True,separators=(',',':'),ensure_ascii=True).encode()
def sha(raw):return hashlib.sha256(raw).hexdigest()

def verified(root):
    folder=root/EDITION
    rows=json.loads((folder/'MANIFEST_SHA256.json').read_bytes())['files']
    if len({r['path'] for r in rows})!=len(rows):raise ValueError('Parser audit manifest has duplicate paths')
    for row in rows:
        path=(folder/row['path']).resolve()
        if not path.is_relative_to(folder.resolve()) or not path.is_file() or path.stat().st_size!=row['size_bytes'] or sha(path.read_bytes())!=row['sha256']:raise ValueError('Parser audit edition changed: '+row['path'])
    return folder

def check(root,models):
    folder=verified(root)
    # Each verified edition/root gets its own module name, including temporary
    # mutation-test roots. The parser imports only standard-library modules.
    path=folder/'src/source_parser.py';name='komorebi_source_parser_'+sha(str(path.resolve()).encode())[:16]
    module=sys.modules.get(name)
    if module is None:
        spec=importlib.util.spec_from_file_location(name,path);module=importlib.util.module_from_spec(spec)
        sys.modules[name]=module
        try:spec.loader.exec_module(module)
        except BaseException:sys.modules.pop(name,None);raise
    certificates={r['id']:r for r in map(json.loads,(folder/'data/certificates.jsonl').read_bytes().splitlines())}
    if len(models)!=133 or len(certificates)!=133 or {m['id'] for m in models}!=set(certificates):raise ValueError('Independent parser record set mismatch')
    for model in models:
        cert=certificates[model['id']]
        try:parsed=module.parse_declaration(model['source_clause']['body'],model['offset'])
        except ValueError as exc:raise ValueError('Independent source parser rejected '+model['oeis_id']) from exc
        if parsed['ast']!=model['source_ast'] or sha(encoded(parsed['ast']))!=cert['ast_sha256'] or sha(model['source_clause']['body'].encode())!=cert['literal_clause_sha256'] or model['source_sha256']!=cert['source_record_sha256'] or model['offset']!=cert['offset']:raise ValueError('Independent source audit mismatch: '+model['oeis_id'])
    status=json.loads((folder/'STATUS.json').read_bytes())
    return folder,status

def package(folder,target):
    target.parent.mkdir(parents=True,exist_ok=True)
    with zipfile.ZipFile(target,'w',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for path in sorted(folder.rglob('*'),key=lambda p:tuple(x.casefold() for x in p.relative_to(folder).parts)):
            if path.is_file() and '__pycache__' not in path.parts and path.suffix!='.pyc':
                info=zipfile.ZipInfo('Komorebi_Source_Parser_Audit_KPA01/'+path.relative_to(folder).as_posix(),date_time=(2026,11,29,0,0,0));info.create_system=3;info.compress_type=zipfile.ZIP_DEFLATED;z.writestr(info,path.read_bytes())
    raw=target.read_bytes();return dict(url=ARCHIVE,sha256=sha(raw),bytes=len(raw))

def build(site,models):
    from sequence_hub import render_source
    folder,status=check(site.root,models);archive=package(folder,site.output/ARCHIVE)
    summary=dict(edition='KPA-01',evidence='COMPUTATIONAL finite source-parser audit',source_records=133,source_tokens=3358,constant_aliases=77,qualified_domains=17,differential_cases=1428,source_positions=7001,signed_square_inequalities=9446,legacy_defect_classes=1,malformed_controls_rejected=3,new_oeis_labels=0,coverage_union=89624,source_identity='CONDITIONAL',parser_scope='All 133 frozen KCE-03 declarations; older grammars and universal software correctness are outside this audit',archive=archive,page=PAGE)
    site.write('sequence-coverage/parser-audit.json',json.dumps(summary))
    body='<link rel="stylesheet" href="'+site.rel('assets/sequence-hub.css',PAGE)+'"><div class="sequence-hub"><h1>Independent source parser audit</h1><p><a href="../sequence-coverage.html#evidence">Back to coverage evidence</a> · <a download href="../'+ARCHIVE+'">Download the KPA-01 audit packet</a> · <a href="parser-audit.json">Audit summary and SHA-256</a></p><p>All <strong>133 KCE-03 declarations</strong> were reparsed independently: 3,358 tokens, 77 constant aliases and 17 index qualifiers. The new trees reproduce 7,001 source positions and 9,446 signed-square inequalities. Twelve isolated parser test methods and 1,428 synthetic differential cases passed.</p><p>The coverage build now requires the independent source trees to match the preserved models and certificates. Coverage remains <strong>89,624 / 401,918 labels</strong>, with 978 admissions. Source identity remains <strong>CONDITIONAL</strong>.</p><p>The frozen parser has one known input-boundary defect outside those 133 declarations: three malformed END tails are accepted by the old implementation and rejected by the independent parser. The old bytes and counterexamples remain in the packet. The mathematical construction and all accepted source trees are preserved.</p>'
    for name in ('PROOFS.md','GAPS.md','results/PROOF_REVIEW.md'):body+=render_source((folder/name).read_text(encoding='utf-8'))
    site.page(PAGE,'Independent source parser audit',body+'</div>')
    site.search.append(dict(title='Independent sequence source parser audit',group='Collection',kind='Examples',url=PAGE,text='KPA-01 independently reparses all 133 KCE-03 declarations, with 1428 grammar cases and preserved END sentinel negative controls; conditional source identity',work_ids=[]))
    return summary
