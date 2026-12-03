"""Measure hosted files, separately from external runtime/download metadata."""
import json
from collections import Counter

REPORT='reader-space.json'
LIMIT=1024**3

def measure(root):
    groups=Counter();extensions=Counter();rows=[]
    for path in root.rglob('*'):
        if path.is_symlink():
            raise ValueError('Hosted size inventory does not follow symbolic links')
        if not path.is_file() or path==root/REPORT:
            continue
        name=path.relative_to(root).as_posix();size=path.stat().st_size
        rows.append(dict(path=name,bytes=size))
        groups[name.split('/')[0]]+=size
        extensions[path.suffix.lower() or '(none)']+=size
    total=sum(r['bytes'] for r in rows)
    return dict(schema=1,revision=json.loads((root/'build-info.json').read_bytes())['collection_revision'],
        scope='Actual hosted file bytes, excluding this report. External URL sizes are not hosted bytes.',
        files=len(rows),measured_bytes=total,size_limit_bytes=LIMIT,headroom_excluding_report_bytes=LIMIT-total,
        directories=[dict(path=k,bytes=v) for k,v in groups.most_common()],
        extensions=[dict(extension=k,bytes=v) for k,v in extensions.most_common()],
        largest=sorted(rows,key=lambda r:(-r['bytes'],r['path']))[:40])

def publish(root):
    report=measure(root)
    (root/REPORT).write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8',newline='\n')
    return report
