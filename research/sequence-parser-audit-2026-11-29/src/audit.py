"""Bounded KCE-03 text-to-AST audit. Author: Komorebi P."""
import argparse,ast,collections,copy,hashlib,importlib.util,json,pathlib,sqlite3,subprocess,sys,time
from source_parser import parse_declaration,Rejected,walk
from source_context import contexts
D=pathlib.Path(__file__).resolve().parents[1]

def digest(raw):return hashlib.sha256(raw).hexdigest()
def encoded(obj):return json.dumps(obj,sort_keys=True,separators=(',',':'),ensure_ascii=True).encode()
def read(path):return [json.loads(line) for line in path.read_bytes().splitlines()]
def imported(name,path):
    spec=importlib.util.spec_from_file_location(name,path);module=importlib.util.module_from_spec(spec)
    sys.modules[name]=module;spec.loader.exec_module(module);return module

def check_component_imports():
    expected={'source_parser.py':{'dataclasses','fractions'},'source_context.py':{'re','source_parser'}}
    for name,allowed in expected.items():
        tree=ast.parse((D/'src'/name).read_text(encoding='utf-8'))
        imports={n.module for n in ast.walk(tree) if isinstance(n,ast.ImportFrom)}|{a.name for n in ast.walk(tree) if isinstance(n,ast.Import) for a in n.names}
        assert imports==allowed,(name,imports)
        assert not any(isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id in ('eval','exec','compile','__import__') for n in ast.walk(tree))

def corpus():
    atoms=['n','2','1.5','(n+1)','sqrt(2)','floor(sqrt(n))','Fibonacci(n)','binomial(2*n,n)']
    expressions={f'({a}){op}({b})' for a in atoms for b in atoms for op in ('+','-','*','/','%','^','**','')}
    for a,b,c in [('2','3','2'),('n','2','3'),('sqrt(2)','n','1.5'),('floor(sqrt(n))','n','2')]:
        for first in ('+','-','*','/','%','^','**'):
            for second in ('+','-','*','/','%','^','**'):
                expressions.add(a+first+b+second+c)
    expressions.update(('-2^2','2^-2','2^3^2','-3!^2','2/3n','1.5 sqrt(n)','n(n-3)/2'))
    return sorted(expressions)

def differential():
    # This comparison harness may load the producer. The audited parser and
    # arithmetic component never import it or call its lexer/parser helpers.
    sys.path.insert(0,str(D/'inputs/kce03'))
    producer=imported('kpa01_frozen_quadratic',D/'inputs/kce03/quadratic.py')
    cases=[]
    for expression in corpus():
        body='a(n)='+expression
        independent=parse_declaration(body,0)['ast'];reference=producer.E.parse(expression)
        assert independent==reference,expression
        cases.append(dict(record_id='KPA-01:DIFF:'+digest(body.encode())[:24],kind='expression',source_sha256=digest(body.encode()),ast_sha256=digest(encoded(independent))))
        body='a(n)=('+expression+')*r, where r=(1+sqrt(5))/2, n>=0'
        independent=parse_declaration(body,0)['ast'];reference=producer.source_expression(body,0)
        assert independent==reference,body
        cases.append(dict(record_id='KPA-01:DIFF:'+digest(body.encode())[:24],kind='alias_and_domain',source_sha256=digest(body.encode()),ast_sha256=digest(encoded(independent))))
    assert len({r['record_id'] for r in cases})==len(cases)
    historical=[]
    for suffix in (' END',' END + 1',' END unresolved_source_tail'):
        body='a(n)=floor(sqrt(n))'+suffix
        old=producer.compile_model(body,0)
        assert old['source_ast']==['call','floor',['call','sqrt',['n']]]
        assert rejected(body,0)
        historical.append(dict(record_id='KPA-01:LEGACY-SENTINEL:'+str(len(historical)+1),body=body,legacy_outcome='FAILED full-consumption negative control: malformed source accepted',new_parser_outcome='rejected',scope='Three controls for one sentinel-collision defect; not accepted source records',legacy_ast_sha256=digest(encoded(old['source_ast']))))
    return cases,historical

def rejected(body,offset):
    try:parse_declaration(body,offset)
    except Rejected:return True
    return False

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--out',required=True,type=pathlib.Path);ap.add_argument('--database',type=pathlib.Path);args=ap.parse_args()
    out=args.out;out.mkdir(parents=True,exist_ok=True);began=time.monotonic()
    pins=json.loads((D/'INPUT_SHA256.json').read_bytes())['files']
    for pin in pins:
        if 'copy_path' in pin:
            raw=(D/pin['copy_path']).read_bytes();assert len(raw)==pin['bytes'] and digest(raw)==pin['sha256']
    check_component_imports()
    # -I/-S keep user packages and site startup out of the new parser tests.
    command=[sys.executable,'-I','-S','-B','-m','unittest','discover','-s',str(D/'tests'),'-v']
    result=subprocess.run(command,check=True,capture_output=True,text=True,timeout=30)
    (out/'unit_tests.txt').write_text(result.stdout+result.stderr,encoding='utf-8')
    assert 'Ran 12 tests' in result.stderr and 'OK' in result.stderr
    arithmetic=imported('kpa01_frozen_arithmetic',D/'inputs/kce03/independent.py')
    models=read(D/'inputs/kce03/models.jsonl');sources={r['id']:r for r in read(D/'inputs/kce03/sources.jsonl')}
    assert len(models)==len(sources)==len({r['id'] for r in models})==133
    stats=collections.Counter();certificates=[];controls=[]
    for model in models:
        source=sources[model['id']];clause=model['source_clause'];offset=source['offset']
        assert model['offset']==offset and model['source_sha256']==source['source_sha256']
        original=[r for r in source['formula_rows'] if r['source_ordinal']==clause['source_ordinal']]
        assert len(original)==1 and clause==dict(field='F',**original[0])
        assert not contexts(source['formula_rows'])[clause['source_ordinal']]
        parsed=parse_declaration(clause['body'],offset)
        assert parsed['ast']==model['source_ast'],model['oeis_id']
        coverage=set()
        for token in parsed['tokens']:
            assert parsed['math_text'][token['start']:token['end']]==token['text']
            coverage.update(range(token['start'],token['end']))
        assert all(i in coverage or ch.isspace() for i,ch in enumerate(parsed['math_text']))
        stats['source_tokens_checked']+=len(parsed['tokens'])
        stats['alias_declarations']+=parsed['alias'] is not None
        stats['qualified_domains']+=parsed['source_lower_bound'] is not None
        text=parsed['math_text'];start,end=parsed['expression_span']
        changed=text[:start]+'('+text[start:end].strip()+')+1'+text[end:]
        altered=parse_declaration(changed,offset)['ast']
        assert altered==['add',model['source_ast'],['const',1,1]]
        stats['semantic_source_mutations_detected']+=1
        mutated=copy.deepcopy(parsed['ast']);mutated=['add',mutated,['const',1,1]]
        assert mutated!=model['source_ast'];stats['ast_mutations_detected']+=1
        for kind,tail in [('unconsumed_suffix',' n=0'),('late_or_duplicate_domain',', n>'+str(offset)),('reserved_or_duplicate_alias',', where n=2')]:
            bad=text+tail;assert rejected(bad,offset),(model['oeis_id'],kind,bad)
            stats[kind+'_mutations_rejected']+=1
            controls.append(dict(record_id='KPA-01:CONTROL:'+model['oeis_id']+':'+kind,id=model['id'],kind=kind,decision='rejected',mutated_text_sha256=digest(bad.encode())))
        contextual=[dict(source_ordinal=-1,body='Conjecture: (Start)'),*source['formula_rows']]
        assert contexts(contextual)[clause['source_ordinal']];stats['uncertain_context_mutations_rejected']+=1
        for j,expected in enumerate(source['terms']):
            n=offset+j;value=arithmetic.value(parsed['ast'],n,stats)
            assert value.denominator==1 and int(value)==expected
            assert arithmetic.normalized_value(model['ast'],n,stats)==value
            stats['independent_source_positions']+=1
        certificates.append(dict(record_id='KPA-01:PARSE:'+model['oeis_id'],id=model['id'],oeis_id=model['oeis_id'],offset=offset,source_identity='CONDITIONAL',evidence='COMPUTATIONAL exhaustive audit of this frozen 133-record set',source_record_sha256=source['source_sha256'],literal_clause_sha256=digest(clause['body'].encode()),source_line=clause['source_line'],source_ordinal=clause['source_ordinal'],source_record_id=clause['source_record_id'],ast_sha256=digest(encoded(parsed['ast'])),token_count=len(parsed['tokens']),source_lower_bound=parsed['source_lower_bound'],constant_alias_name=parsed['alias']['name'] if parsed['alias'] else None,expression_character_span=parsed['expression_span'],source_attribution=parsed['attribution']))
    cases,historical=differential()
    database=dict(status='not rerun in portable mode; inherited KCE-03 row binding',sequence_rows=0,formula_rows=0)
    if args.database:
        pin=next(r for r in pins if r['path'].endswith('oeis_formula_catalogue.sqlite'))
        raw=args.database.read_bytes();assert digest(raw)==pin['sha256'] and len(raw)==pin['bytes'];del raw
        connection=sqlite3.connect(args.database.resolve().as_uri()+'?mode=ro',uri=True)
        for model in models:
            source=sources[model['id']]
            row=connection.execute('select name,offset_first,terms,sha256 from sequence where id=?',(model['id'],)).fetchone()
            assert row==(source['name'],source['offset'],','.join(map(str,source['terms'])),source['source_sha256'])
            stored=list(connection.execute('select line,body from formula where id=? order by line',(model['id'],)))
            assert stored==[(r['source_line'],r['body']) for r in source['formula_rows']]
            database['sequence_rows']+=1;database['formula_rows']+=len(stored)
        connection.close();database.update(status='PASS',sha256=pin['sha256'])
    for filename,rows in [('certificates.jsonl',certificates),('obstructions.jsonl',controls),('differential.jsonl',cases),('historical_failure_controls.jsonl',historical)]:
        (out/filename).write_bytes(b''.join(encoded(r)+b'\n' for r in rows))
    report=dict(checkpoint='KPA-01',author='Komorebi P.',outcome='implementation and finite assertion verified in stated range',source_records=133,source_identity='CONDITIONAL',coverage_union=89624,new_oeis_labels=0,new_formula_records=0,source_parser='Independent character scanner, recursive-descent precedence grammar and structural constant-alias substitution',parser_imports=['dataclasses','fractions'],parser_unit_methods=12,isolated_standard_library_tests=True,differential_cases=len(cases),differential_scope='Synthetic grammar expressions and alias/domain wrappers; not OEIS admissions',historical_malformed_controls=len(historical),historical_defect_classes=1,historical_control_result='Legacy END sentinel collision is reproduced; all three malformed controls rejected by the independent parser; none is a frozen accepted declaration',database=database,elapsed_seconds=time.monotonic()-began,**dict(stats),non_claims=['Not formal verification of every parser input','Not an independent human theorem referee','Does not prove all-index OEIS source identities','The previous guard/compiler audit is retained, not replaced','No new labels or pair censuses'])
    assert report['independent_source_positions']==7001 and report['squared_inequality_checks']==9446
    (out/'audit.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(report))

if __name__=='__main__':main()
