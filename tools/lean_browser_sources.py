"""A deterministic browser subset of a verified complete Lean runner archive.

Only delivery changes: retained bytes and import plans belong to the complete
runner and catalogue. Packaging verifies no Lean proof.
"""
import hashlib
import io
import json
from pathlib import PurePosixPath
import zipfile
from lean_runner import safe_path
from lean_execution import re_license

BROWSER_BUNDLE='lean/browser/sources.zip'
OFFLINE_BUNDLE='downloads/komorebi-lean-runner.zip'

def sha(raw):return hashlib.sha256(raw).hexdigest()

def selected_members(catalog,inputs):
    selected=set(inputs)
    if not selected:raise ValueError('Browser source subset is empty')
    for path,record in inputs.items():
        safe_path(path)
        if PurePosixPath(path).suffix!='.lean':raise ValueError('Expected a retained Lean source')
        original=catalog['inputs'].get(path)
        if not original or any(original[k]!=record[k] for k in ['sha256','size','work']):
            raise ValueError('Browser input identity differs from complete runner: '+path)
    licenses={p for p in catalog['inputs'] if re_license(PurePosixPath(p).name)}
    for path in licenses:safe_path(path)
    return selected,licenses

def manifest(catalog,inputs,offline,revision):
    if catalog['source_revision']!=revision:raise ValueError('Runner source revision differs')
    selected,licenses=selected_members(catalog,inputs)
    return dict(schema=1,record_id='SFA-18:browser-source-subset',source_revision=revision,
        offline=dict(path=OFFLINE_BUNDLE,size=offline['size'],sha256=offline['sha256'],
            export_url='https://github.com/KomorebiP/The-Komorebi-Program/releases/download/reader-downloads-'+revision+'/komorebi-lean-runner.zip'),
        sources=len(selected),licenses=len(licenses),
        files=[dict(path=p,role='lean-source' if p in selected else 'license',
                    **{k:catalog['inputs'][p][k] for k in ['sha256','size','work']}) for p in sorted(selected|licenses)],
        scope='Byte-identical browser input subset with all retained license notices. Complete project setup remains in the offline runner. No proof checking is performed by packaging.')

def build(archive,catalog,inputs,offline,revision):
    if len(archive.namelist())!=len(set(archive.namelist())):raise ValueError('Duplicate complete-runner archive member')
    record=manifest(catalog,inputs,offline,revision);out=io.BytesIO()
    with zipfile.ZipFile(out,'w',zipfile.ZIP_DEFLATED) as target:
        def put(name,raw,mode=0o100644):
            safe_path(name);info=zipfile.ZipInfo(name,(2020,1,1,0,0,0));info.compress_type=zipfile.ZIP_DEFLATED
            info.create_system=3;info.external_attr=mode<<16;target.writestr(info,raw,compresslevel=9)
        put('LICENSE.md',archive.read('LICENSE.md'))
        put('SOURCE.json',(json.dumps(record,ensure_ascii=False,indent=2)+'\n').encode())
        put('README.txt',('Komorebi P. - browser source payload\n\n'
            'Retained source bytes, hashes and license notices are unchanged.\n'
            'This payload supplies the browser workspace; it is not the native runner.\n'
            'Use the complete offline runner identified in SOURCE.json for project\n'
            'setup, toolchains and the native runner. Packaging does not check proofs.\n').encode())
        for row in record['files']:
            name='inputs/'+row['path'];raw=archive.read(name)
            if len(raw)!=row['size'] or sha(raw)!=row['sha256']:raise ValueError('Retained subset member checksum differs: '+row['path'])
            put(name,raw,archive.getinfo(name).external_attr>>16 or 0o100644)
    raw=out.getvalue();verify(archive,raw,catalog,inputs,offline,revision)
    return raw,record

def verify(complete,raw,catalog,inputs,offline,revision):
    expected=manifest(catalog,inputs,offline,revision)
    with zipfile.ZipFile(io.BytesIO(raw)) as subset:
        names=subset.namelist()
        if len(names)!=len(set(names)):raise ValueError('Duplicate browser archive member')
        for name in names:safe_path(name)
        wanted={'LICENSE.md','SOURCE.json','README.txt'}|{'inputs/'+r['path'] for r in expected['files']}
        if set(names)!=wanted:raise ValueError('Browser archive member set differs')
        if json.loads(subset.read('SOURCE.json'))!=expected:raise ValueError('Browser source manifest differs')
        if subset.read('LICENSE.md')!=complete.read('LICENSE.md'):raise ValueError('Repository license differs')
        for row in expected['files']:
            name='inputs/'+row['path'];value=subset.read(name)
            if value!=complete.read(name) or len(value)!=row['size'] or sha(value)!=row['sha256']:raise ValueError('Browser source bytes differ: '+row['path'])
    return dict(sources=expected['sources'],licenses=expected['licenses'],bytes=len(raw),sha256=sha(raw))
