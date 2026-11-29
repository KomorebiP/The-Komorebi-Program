"""Authenticated compact classifiers and separately sourced archived names."""
import functools,hashlib,json
EDITION='research/sequence-workspace-2026-11-29'
def sha(raw):return hashlib.sha256(raw).hexdigest()
@functools.lru_cache(maxsize=12)
def decoded(path,digest):return json.loads(path.read_bytes())
def load(root):
    folder=root/EDITION;pins=json.loads((folder/'DATA_SHA256.json').read_bytes())
    for row in pins['files']:
        path=(folder/row['path']).resolve()
        if not path.is_relative_to(folder.resolve()) or not path.is_file():raise ValueError('Workspace index path changed')
        raw=path.read_bytes()
        if len(raw)!=row['bytes'] or sha(raw)!=row['sha256']:raise ValueError('Workspace index changed: '+row['path'])
    models=root/'research/sequence-federation-2026-11-28/inputs/rational-models.jsonl.gz'
    if sha(models.read_bytes())!=pins['models_sha256']:raise ValueError('Workspace model source changed')
    values={row['path'].rsplit('/',1)[1]:decoded(folder/row['path'],row['sha256']) for row in pins['files']}
    names=values['rational-names.json'];lane=values['lane-index.json'];modular=values['modular-membership-index.json']
    if len(names['names'])!=41013 or [r[0] for r in names['names']]!=modular['ids'] or [r[0] for r in lane['labels']]!=modular['ids']:raise ValueError('Workspace cohort metadata mismatch')
    return folder,pins,dict(names['names']),lane,modular
def build(site):
    folder,pins,_,lane,modular=load(site.root)
    for name in ('lane-index.json','modular-membership-index.json'):
        target=site.output/'sequence-workspace'/name;target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes((folder/'data'/name).read_bytes())
    metadata=dict(schema=1,edition='UWS-01',source_identity='CONDITIONAL',models_sha256=pins['models_sha256'],names_source=pins['metadata_source'],coverage_union=89624,admission_records=978,model_labels=41013,lane_counts=lane['counts'],moduli=modular['moduli'],files=[dict(path='sequence-workspace/'+row['path'].split('/')[-1],bytes=row['bytes'],sha256=row['sha256']) for row in pins['files'] if not row['path'].endswith('rational-names.json')])
    site.write('sequence-workspace/metadata.json',json.dumps(metadata))
    if (folder/'MANIFEST_SHA256.json').is_file():metadata['archive']=build_research(site,folder)
    return metadata

def build_research(site,folder):
    import zipfile
    from sequence_hub import render_source
    manifest=json.loads((folder/'MANIFEST_SHA256.json').read_bytes())
    listed=[row['path'] for row in manifest['files']]
    actual={p.relative_to(folder).as_posix() for p in folder.rglob('*') if p.is_file() and '__pycache__' not in p.parts and p.suffix!='.pyc'}
    if len(listed)!=len(set(listed)) or set(listed)|{'MANIFEST_SHA256.json'}!=actual:raise ValueError('Workspace packet member set changed')
    for row in manifest['files']:
        path=(folder/row['path']).resolve()
        if not path.is_relative_to(folder.resolve()):raise ValueError('Unsafe workspace packet path')
        raw=path.read_bytes()
        if len(raw)!=row['size_bytes'] or sha(raw)!=row['sha256']:raise ValueError('Workspace packet changed: '+row['path'])
    archive_path='downloads/komorebi-sequence-workspace-uws01.zip';target=site.output/archive_path;target.parent.mkdir(parents=True,exist_ok=True)
    with zipfile.ZipFile(target,'w',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for path in sorted(folder.rglob('*'),key=lambda p:tuple(v.lower() for v in p.relative_to(folder).parts)):
            if path.is_file() and '__pycache__' not in path.parts and path.suffix!='.pyc':
                info=zipfile.ZipInfo('Komorebi_Sequence_Workspace_UWS01/'+path.relative_to(folder).as_posix(),date_time=(2026,11,29,0,0,0));info.create_system=3;info.compress_type=zipfile.ZIP_DEFLATED;z.writestr(info,path.read_bytes())
    archive=dict(url=archive_path,bytes=target.stat().st_size,sha256=sha(target.read_bytes()))
    site.write('sequence-workspace/archive.json',json.dumps(archive));site.write('sequence-workspace/source-manifest.json',json.dumps(manifest))
    body='<div class="sequence-hub"><h1>Unified sequence workspace: scope and independent checks</h1><p><a href="../sequence-library.html">Open the workspace</a> · <a href="../'+archive_path+'" download>Download the standalone audit packet</a> · <a href="archive.json">Archive hash</a></p><p>Archived name metadata: The OEIS Foundation Inc. and contributors, <a href="https://creativecommons.org/licenses/by-sa/4.0/">CC BY-SA 4.0</a>. Display names are a separately pinned metadata join; model identities remain CONDITIONAL.</p>'
    for name in ('PROOFS.md','GAPS.md'):body+=render_source((folder/name).read_text(encoding='utf-8'))
    site.page('sequence-workspace/proofs.html','Unified sequence workspace proofs and audit',body+'</div>')
    return archive
