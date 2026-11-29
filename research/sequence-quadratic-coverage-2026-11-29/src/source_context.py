"""Retain uncertainty scopes surrounding literal formula rows."""
import re
from legacy_expressions import UNCERTAIN
START=re.compile(r'\(\s*Start\s*\)',re.I)
END=re.compile(r'\(\s*End\s*\)',re.I)
LOOSE=re.compile(r'^\s*(?:Conjectur\w*|Empirical)(?:\s+[^:=()]*)?\s*:\s*$',re.I)

def uncertain_contexts(rows):
    active=[];loose=None;out={}
    for row in rows:
        body=row['body']
        if START.search(body):active.append(body)
        if LOOSE.fullmatch(body):loose=body
        warnings=[v for v in active if UNCERTAIN.search(v)]
        if loose:warnings.append(loose)
        out[row['source_ordinal']]=warnings
        if END.search(body):
            if active:active.pop()
            loose=None
    return out
