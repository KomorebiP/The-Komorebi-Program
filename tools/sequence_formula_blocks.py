"""Lossless source-line grouping, not semantic normalization. Komorebi P."""
import re

def formula_blocks(lines):
    blocks=[]; current=None; explicit=0
    balance=lambda text:sum((1 if c in '([{' else -1 if c in ')]}' else 0) for c in text)
    for index,line in enumerate(lines):
        if not isinstance(line.get('body'),str) or type(line.get('line')) is not int:
            raise ValueError('Invalid source line')
        body=line['body'];starts=bool(re.search(r'\(Start\)',body,re.I));ends=bool(re.search(r'\(End\)',body,re.I))
        previous=current['lines'][-1] if current else None
        adjacent=previous and line['line']==previous['line']+1
        continued=adjacent and (explicit>0 or not starts and (
            current['balance']>0 or re.search(r'[=+*/^,\\]\s*$',previous['body']) or re.search(r'^\s{2,}\S',body)
            or re.search(r'^\s*(?:From\s+_[^_]+_.*:|For\s+[^:]+:|where\s+[^:]+:)\s*$',previous['body'],re.I)
            or re.search(r'^\s*-\s+_[^_]+_,\s+[A-Z][a-z]{2}\s+\d{1,2}\s+\d{4}',body)
            or re.search(r'^\s*[+*/^]',body) and not re.search(r'[.;]\s*$',previous['body'])))
        if not continued:
            current=dict(lines=[],reason='explicit OEIS block' if starts else 'source entry',balance=0,closed=True);blocks.append(current)
        if starts:explicit+=1;current.update(reason='explicit OEIS block',closed=False)
        current['lines'].append(dict(line));current['balance']+=balance(body)
        if ends and explicit:explicit-=1;current['closed']=explicit==0
        if explicit and (index+1==len(lines) or lines[index+1]['line']!=line['line']+1):current['closed']=False;explicit=0
    for block in blocks:
        block['first']=block['lines'][0]['line'];block['last']=block['lines'][-1]['line']
        block['body']='\n'.join(line['body'] for line in block['lines']);block.pop('balance')
    return blocks

def source_formula_lines(raw,sequence_id):
    """Retain indentation after the single field/ID separator and physical positions."""
    pattern=re.compile(r'^%F[ \t]+(A\d{6})(?:[ \t](.*))?$')
    result=[]
    for physical,text in enumerate(raw.splitlines(),1):
        match=pattern.match(text)
        if match and match[1]==sequence_id:result.append(dict(line=physical,body=match[2] or ''))
    return result
