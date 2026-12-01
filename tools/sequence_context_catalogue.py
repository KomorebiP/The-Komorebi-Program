"""Read-only source-context compilation; no OEIS admissions. Komorebi P."""
from collections import Counter
from itertools import groupby
from pathlib import Path
import argparse,hashlib,json,re,sqlite3
from sequence_formula_blocks import formula_blocks,scan_source
from sequence_context_parser import parse_context,evaluate_tree,Rejected,UnsupportedEvaluation,uncertain,PROFILE,walk
from sequence_context_models import derive_model,UnsupportedModel
from check_sequence_context_models import verify_model

DATABASE_SHA256='90a2d5253b0a4e7992675b3959fc1c7c7a4e8bec4f995facd94cb0487859a532'

def sha(raw):return hashlib.sha256(raw).hexdigest()
def encode(value):return json.dumps(value,ensure_ascii=False,sort_keys=True,separators=(',',':')).encode()

def blocked_context(rows):
    active=[];loose=False;result={}
    for row in rows:
        body=row['body'];markers=scan_source(body)['markers']
        for marker in markers:
            if marker=='start':active.append(uncertain(body))
        if uncertain(body):loose=True
        result[row['line']]=loose or any(active)
        for marker in markers:
            if marker=='end':
                if active:active.pop()
                loose=False
    return result

def condition_headers(rows):
    """Retain the start of a scoped condition, even across physical gaps.

    A standalone For/If/When header remains active until an explicit End.
    The parser must consume that header inside the same connected block;
    otherwise the candidate is deferred. This intentionally over-rejects.
    """
    header=None;result={}
    for row in rows:
        body=row['body'].strip();markers=scan_source(body)['markers']
        if re.match(r'^(?:\(Start\)\s*)?(?:only\s+)?(?:for|if|when|assuming|provided)\b',body,re.I) and (body.endswith(':') or not re.search(r'\ba\s*\(\s*n\s*\)\s*=',body,re.I)):
            header=row['line']
        result[row['line']]=header
        if 'end' in markers:header=None
    return result

def compile_database(path,output):
    path=Path(path).resolve();raw_hash=hashlib.file_digest(path.open('rb'),'sha256').hexdigest()
    if raw_hash!=DATABASE_SHA256:raise ValueError('Original database hash mismatch')
    db=sqlite3.connect(path.as_uri()+'?mode=ro',uri=True);counts=Counter();candidates=[];sources=[];failures=[]
    stream=db.execute('SELECT id,line,body,notation_mask FROM formula ORDER BY id,line')
    for sid,group in groupby(stream,key=lambda r:r[0]):
        rows=[dict(line=line,body=body,notation_mask=mask) for _,line,body,mask in group];counts['labels_scanned']+=1;counts['physical_lines']+=len(rows)
        warnings=blocked_context(rows);headers=condition_headers(rows);blocks=formula_blocks(rows);counts['source_blocks']+=len(blocks);owner=None;owner_records=[]
        for block in blocks:
            body=block['body']
            if not re.search(r'\ba\s*\(\s*n\s*\)\s*=',body,re.I) or not re.search(r'\bwhere\b|\bn\s*(?:>=|>)',body,re.I):continue
            counts['context_blocks_considered']+=1
            if not block['closed'] or block['diagnostics']:counts['structural_context_deferred']+=1;continue
            if any(warnings[line['line']] for line in block['lines']):counts['uncertain_context_deferred']+=1;continue
            block_lines={line['line'] for line in block['lines']}
            if any(headers[line] is not None and headers[line] not in block_lines for line in block_lines):counts['unconsumed_header_deferred']+=1;continue
            if owner is None:
                name,offset,terms,source_sha=db.execute('SELECT name,offset_first,terms,sha256 FROM sequence WHERE id=?',(sid,)).fetchone()
                owner=dict(id=f'A{sid:06d}',name=name,offset=offset,terms_csv=terms,source_record_sha256=source_sha,formulas=rows)
            if type(owner['offset']) is not int:counts['inexact_offset_deferred']+=1;continue
            try:parsed=parse_context(body,owner['offset'])
            except Rejected as error:counts['parse_deferred']+=1;counts['parse:'+str(error).split(':')[0]]+=1;continue
            counts['parsed_declarations']+=1
            values=owner['terms_csv'].strip(', ').split(',');first=int(parsed['domain']['first_index']);skip=first-owner['offset'];available=min(24,len(values)-skip)
            if available<20:counts['insufficient_source_window']+=1;continue
            expected=values[skip:skip+available]
            if any(not re.fullmatch(r'0|-?[1-9]\d*',v) or len(v)>4096 for v in expected):counts['source_value_resource_deferred']+=1;continue
            try:
                for k,value in enumerate(expected):
                    actual=evaluate_tree(parsed['expanded_ast'],first+k)
                    if actual.denominator!=1 or actual.numerator!=int(value):raise ArithmeticError('finite source mismatch')
            except UnsupportedEvaluation as error:counts['evaluation_deferred']+=1;counts['evaluation:'+str(error)]+=1;continue
            except ArithmeticError:
                counts['finite_mismatch']+=1
                if len(failures)<40:failures.append(dict(id=owner['id'],first_line=block['first'],index=first+k,expected=value,actual=str(actual),source_sha256=sha(body.encode())))
                continue
            record=dict(record_id='SFA-08:source:'+owner['id']+':'+str(block['first'])+':'+sha(encode(parsed))[:16],oeis_id=owner['id'],source_record_sha256=owner['source_record_sha256'],source_block_sha256=sha(encode(block['lines'])),source_lines=block['lines'],source_url='https://oeis.org/'+owner['id'],parsed=parsed,verification='finite_checked',source_identity='CONDITIONAL',checked_terms=available,training_terms=12,holdout_terms=available-12,window=dict(offset=str(first),terms=expected),scope='Parsed expression with retained local definitions and literal lower bound; finite agreement is not an OEIS identity proof.')
            try:model=derive_model(parsed)
            except UnsupportedModel as error:counts['model_deferred']+=1;counts['model:'+str(error)]+=1
            else:
                certificate=verify_model(parsed,model)
                record['model']=model;record['model_certificate']=certificate;counts['certified_expression_models']+=1
            candidates.append(record);owner_records.append(record['record_id']);counts['finite_checked']+=1;counts['checked_values']+=available
            counts['variable_alias_candidates']+=any(any(t[0]=='n' for t in walk(a['ast'])) for a in parsed['aliases'])
            counts['alias_chain_candidates']+=any(a['dependencies'] for a in parsed['aliases']);counts['tail_candidates']+=parsed['domain']['tail_only']
        if owner_records:sources.append(owner)
    if counts['physical_lines']!=547653 or counts['labels_scanned']!=193545:raise ValueError('Incomplete retained source population')
    out=Path(output);out.mkdir(parents=True,exist_ok=True)
    for name,rows in [('candidates.jsonl',candidates),('sources.jsonl',sources)]:
        (out/name).write_text(''.join(json.dumps(row,ensure_ascii=False,separators=(',',':'))+'\n' for row in rows),encoding='utf-8',newline='\n')
    report=dict(record_id='SFA-08:source-census',status='COMPUTATIONAL finite source checks only',profile=PROFILE,database_sha256=raw_hash,counts=dict(counts),candidate_records=len(candidates),source_labels=len(sources),new_oeis_admissions=0,source_identity='CONDITIONAL',finite_mismatch_examples=failures)
    (out/'census.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8',newline='\n');return report

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--db',type=Path,required=True);p.add_argument('--output',type=Path,required=True);a=p.parse_args();report=compile_database(a.db,a.output);print(json.dumps({k:v for k,v in report.items() if k!='finite_mismatch_examples'}))
