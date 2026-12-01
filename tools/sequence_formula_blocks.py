"""Lossless source-line grouping, not semantic normalization. Komorebi P."""
import re
PARSER_PROFILE='SFA-04:connected-context-v2'
ATTRIBUTION=re.compile(r'^\s*-\s+_[^_]+_,')
CONDITION=re.compile(r'^\s*(?:For|where|with|if|when|provided|assuming|unless)\b',re.I)
EXPRESSION=re.compile(r'=|\bg\.?f\.?\b|\bSum\b|\bProduct\b',re.I)

def scan_source(text):
    """Mask quoted text for structural decisions; never modify source bodies."""
    masked=[];quote=None;escaped=False
    for i,c in enumerate(text):
        if quote:
            masked.append(' ')
            if escaped:escaped=False
            elif c=='\\':escaped=True
            elif c==quote:quote=None
        elif c=='"' or c=="'" and (i==0 or not (text[i-1].isalnum() or text[i-1] in '_.)]}')):
            quote=c;masked.append(' ')
        else:masked.append(c)
    masked=''.join(masked);markers=re.findall(r'\((Start|End)\)',masked,re.I)
    return dict(masked=masked,markers=[m.lower() for m in markers],brackets=re.findall(r'[()\[\]{}]',re.sub(r'\((?:Start|End)\)','',masked,flags=re.I)),quote_open=bool(quote))

def line_role(text):
    s=scan_source(text)
    if s['markers']:return 'context'
    if ATTRIBUTION.search(text) or re.match(r'^\s*From\s+_',text,re.I):return 'attribution'
    if CONDITION.search(text):return 'condition'
    if re.match(r'^\s*(?:Here\b|Note\b|Proof\b|Example\b|\||-{4})',text,re.I):return 'context'
    return 'expression' if EXPRESSION.search(s['masked']) else 'context'

def condition_header(text):
    # A complete conditional statement or an attributed entry is not a header
    # for the next independent formula. Ambiguous unclosed context is retained.
    return bool(CONDITION.search(text) and (text.rstrip().endswith(':') or not (
        re.search(r'\s+-\s+_[^_]+_,',text) or re.search(r'\bthen\b\s+\S',scan_source(text)['masked'],re.I))))

def advance(stack,brackets,diagnostics):
    pairs={')':'(',']':'[','}':'{'}
    for c in brackets:
        if c in '([{':stack.append(c)
        elif not stack:diagnostics.add('mismatched_delimiter')
        elif stack.pop()!=pairs[c]:diagnostics.add('mismatched_delimiter')

def formula_blocks(lines):
    blocks=[]; current=None; explicit=0
    for index,line in enumerate(lines):
        if not isinstance(line.get('body'),str) or type(line.get('line')) is not int:
            raise ValueError('Invalid source line')
        if line['line']<0 or index and line['line']<=lines[index-1]['line']:raise ValueError('Source lines must be in strictly increasing physical order')
        body=line['body'];scan=scan_source(body);starts='start' in scan['markers']
        previous=current['lines'][-1] if current else None
        adjacent=previous and line['line']==previous['line']+1
        tail_condition=CONDITION.search(body) and not body.rstrip().endswith(':')
        operator=re.search(r'^\s*[+*/^\-]',body) and not ATTRIBUTION.search(body)
        continued=adjacent and not current['stop'] and (explicit>0 or not starts and (
            current['stack'] or re.search(r'[=+*/^,\\]\s*$',previous['body']) or re.search(r'^\s{2,}\S',body)
            or re.search(r'^\s*From\s+_[^_]+_.*:\s*$',previous['body'],re.I)
            or condition_header(previous['body']) and (not current['math'] or previous['body'].rstrip().endswith(':'))
            or re.search(r'^\s*-\s+_[^_]+_,\s+[A-Z][a-z]{2}\s+\d{1,2}\s+\d{4}',body)
            or operator and current['math'] and not re.search(r'[.;]\s*$',previous['body'])
            or tail_condition and current['math']
            or re.match(r'^\s*a\(\s*-?\d+\s*\)\s*=',body) and current['recurrence']))
        if not continued:
            current=dict(lines=[],reason='explicit OEIS block' if starts else 'source entry',closed=True,stack=[],diagnostics=set(),stop=False,math=False,recurrence=False,profile=PARSER_PROFILE);blocks.append(current)
        for marker in scan['markers']:
            if marker=='start':explicit+=1;current.update(reason='explicit OEIS block',closed=False)
            elif explicit:explicit-=1;current['closed']=explicit==0
            else:current['diagnostics'].add('orphan_end')
        current['lines'].append(dict(line));advance(current['stack'],scan['brackets'],current['diagnostics'])
        if scan['quote_open']:current['diagnostics'].add('unclosed_quote')
        current['math']|=line_role(body)=='expression';current['recurrence']|=bool(re.search(r'a\(\s*n\s*[-+]\s*\d+',scan['masked']))
        current['stop']=bool(scan['markers'] and scan['markers'][-1]=='end' and explicit==0)
        if explicit and (index+1==len(lines) or lines[index+1]['line']!=line['line']+1):current['closed']=False;explicit=0
    for block in blocks:
        block['first']=block['lines'][0]['line'];block['last']=block['lines'][-1]['line']
        block['body']='\n'.join(line['body'] for line in block['lines'])
        if block['stack']:block['diagnostics'].add('unclosed_delimiter')
        if not block['closed']:block['diagnostics'].add('unclosed_start')
        block['diagnostics']=sorted(block['diagnostics'])
        for key in ['stack','stop','math','recurrence']:block.pop(key)
    return blocks

def block_parts(block):
    parts=[];expression=None
    for line in block['lines']:
        role=line_role(line['body']);scan=scan_source(line['body'])
        continuing=expression is not None and role=='expression' or expression is not None and role=='context' and not scan['markers'] and (expression['stack'] or re.search(r'[=+*/^,\\]\s*$',expression['lines'][-1]['body']) or re.match(r'^\s{2,}\S|^\s*[+*/^\-]',line['body']))
        # A fresh assignment is a separate expression unless the preceding line is open.
        if continuing and role=='expression' and not expression['stack'] and not re.search(r'[=+*/^,\\]\s*$',expression['lines'][-1]['body']):continuing=False
        if continuing:
            expression['lines'].append(dict(line));advance(expression['stack'],scan['brackets'],set());continue
        expression=None;part=dict(kind='expression' if role=='expression' else 'context',role=role,lines=[dict(line)],stack=[]);advance(part['stack'],scan['brackets'],set());parts.append(part)
        if role=='expression':expression=part
    for part in parts:
        part.pop('stack');part.update(body='\n'.join(l['body'] for l in part['lines']),first=part['lines'][0]['line'],last=part['lines'][-1]['line'])
    return parts

def normalization_source(block):
    if not block['closed'] or block.get('diagnostics'):return None
    parts=block_parts(block)
    if any(p['role'] not in ['expression','attribution'] for p in parts) or sum(p['role']=='expression' for p in parts)!=1:return None
    return ' '.join(block['body'].split())

def source_formula_lines(raw,sequence_id):
    """Retain indentation after the single field/ID separator and physical positions."""
    pattern=re.compile(r'^%F[ \t]+(A\d{6})(?:[ \t](.*))?$')
    result=[]
    for physical,text in enumerate(raw.splitlines(),1):
        match=pattern.match(text)
        if match and match[1]==sequence_id:result.append(dict(line=physical,body=match[2] or ''))
    return result
