"""Source-declared causal integer recurrences; no fitted coefficients."""
import re
from expressions import *

def compile_recurrence(body,i,o,terms,parents):
    s=clause(body);m=re.fullmatch(r'a\(n\)\s*=\s*(.+)',s,re.I);need(m,'not a recurrence declaration')
    rhs=m[1];lags=[int(k) for k in re.findall(r'\ba\(\s*n\s*-\s*(\d+)\s*\)',rhs,re.I)]
    need(lags and min(lags)>=1 and max(lags)<=24,'causal constant lag grammar')
    order=max(lags);tail=o+order;initial_text=''
    range_match=re.search(r'(?:\s+for\s+|,\s*)(?:integer\s+)?n\s*(>=|>)\s*(\d+)',rhs,re.I)
    if range_match:
        tail=max(tail,int(range_match[2])+(range_match[1]=='>'))
        initial_text=rhs[range_match.end():];rhs=rhs[:range_match.start()].strip().rstrip(',;')
    elif m0:=re.search(r'(?:\s+with\s+|;\s*|,\s*)(?=a\(\d+\))',rhs,re.I):
        initial_text=rhs[m0.start():];rhs=rhs[:m0.start()].strip()
    init=terms[:tail-o];need(len(init)==tail-o and len(terms)-len(init)>=5,'recurrence initial or replay range cap')
    if initial_text.strip():
        rest=initial_text.strip().lstrip(',; ').removeprefix('with ').strip()
        pat=re.compile(r'(a\(\d+\)(?:\s*=\s*a\(\d+\))*)\s*=\s*(-?\d+)')
        for a in list(pat.finditer(rest)):
            for k in re.findall(r'a\((\d+)\)',a[1]):
                j=int(k)-o;need(0<=j<len(init) and init[j]==int(a[2]),'declared recurrence initial mismatch')
        residue=pat.sub('',rest);need(re.fullmatch(r'[\s,;.]*(?:and[\s,;.]*)*',residue or ''),'unsupported recurrence qualifier')
    rhs=re.sub(r'\ba\(\s*n\s*-\s*(\d+)\s*\)',lambda m:f'A{i:06d}(n-{m[1]})',rhs,flags=re.I)
    x=parse(rhs);p=dict(parents);p[i]={'offset':o}
    def causal(y):
        if y[0]=='ref' and y[1]==i:
            A,B=affine(y[2]);need(A==1 and -24<=B<=-1,'self reference is not a positive constant lag')
        for z in y[1:]:
            if isinstance(z,list):causal(z)
    causal(x)
    try:need(validate(x,tail,p)=='Z','noninteger recurrence grammar');low=None
    except Reject:
        need(all(v>=0 for v in init),'nonnegative recurrence invariant initial')
        p[i]['lower']=0
        need(validate(x,tail,p)=='Z','noninteger recurrence grammar')
        bound=lower_bound(x,tail,p);need(bound is not None and bound>=0,'nonnegative recurrence invariant step');low=0
    refs=dependencies(x);need(refs<=(set(parents)|{i}),'unavailable recurrence parent')
    return {'ast':x,'tail_start':tail,'initial_values':init,'lower':low,'parent_ids':sorted(refs-{i})}
