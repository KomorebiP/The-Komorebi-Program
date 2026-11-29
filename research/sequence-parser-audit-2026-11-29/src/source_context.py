"""Separate scan of explicit uncertainty scopes, without producer imports."""
import re
from source_parser import uncertain

MARKER = re.compile(r'\(\s*(start|end)\s*\)', re.IGNORECASE)


def contexts(rows):
    active = []
    loose = None
    result = {}
    for row in rows:
        body = row['body']
        markers = [m.group(1).casefold() for m in MARKER.finditer(body)]
        for marker in markers:
            if marker == 'start':
                active.append(body)
        if uncertain(body) and body.strip().endswith(':') and not markers:
            loose = body
        warnings = [text for text in active if uncertain(text)]
        if loose is not None:
            warnings.append(loose)
        if uncertain(body):
            warnings.append(body)
        result[row['source_ordinal']] = warnings
        for marker in markers:
            if marker == 'end':
                if active:
                    active.pop()
                loose = None
    return result
