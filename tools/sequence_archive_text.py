"""Deliver literal archived text from a hash-bound source projection. Komorebi P."""
import hashlib,html,json,re,zipfile
EDITION='research/sequence-access-2026-11-30'
ARCHIVE='downloads/komorebi-sequence-access-sui01.zip'
def build(site):
    folder=site.root/EDITION
    members=json.loads((folder/'MANIFEST_SHA256.json').read_bytes())['files']
    if {p.relative_to(folder).as_posix() for p in folder.rglob('*') if p.is_file()}!={r['path'] for r in members}|{'MANIFEST_SHA256.json'}:raise ValueError('Sequence access source member set changed')
    for row in members:
        path=(folder/row['path']).resolve()
        if not path.is_relative_to(folder.resolve()) or not path.is_file():raise ValueError('Invalid sequence access source path')
        raw=path.read_bytes()
        if len(raw)!=row['size_bytes'] or hashlib.sha256(raw).hexdigest()!=row['sha256']:raise ValueError('Sequence access source changed: '+row['path'])
    source_manifest=(folder/'data/archive/manifest.json').read_bytes()
    corpus=json.loads(source_manifest)
    revision=getattr(site,'revision','local-preview')
    public=bool(re.fullmatch('[0-9a-f]{40}',revision)) and not getattr(site,'archive_preview_local',False)
    corpus['base_url']=('https://raw.githubusercontent.com/KomorebiP/The-Komorebi-Program/'+revision+'/'+EDITION+'/data/archive/') if public else './data/'
    corpus['delivery_revision']=revision
    raw=(json.dumps(corpus,ensure_ascii=False,separators=(',',':'))+'\n').encode()
    site.write('sequence-archive-text/manifest.json',raw.decode())
    # Preview only: production reads immutable, CORS-enabled GitHub source blobs.
    # This avoids silently overflowing the existing Pages storage budget.
    if not public:
        for shard in corpus['shards']:
            target=site.output/'sequence-archive-text/data'/shard['path'];target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes((folder/'data/archive'/shard['path']).read_bytes())
    target=site.output/ARCHIVE;target.parent.mkdir(parents=True,exist_ok=True)
    with zipfile.ZipFile(target,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for path in sorted(folder.rglob('*')):
            if path.is_file():
                info=zipfile.ZipInfo(path.relative_to(folder).as_posix(),date_time=(2026,11,30,0,0,0));info.create_system=3;info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o100644<<16;z.writestr(info,path.read_bytes())
    rows=''.join('<li><a href="'+html.escape(corpus['base_url']+s['path'],quote=True)+'">A'+str(s['bucket']*10000).zfill(6)+' range · '+str(s['formula_lines'])+' archived lines (gzip JSON)</a></li>' for s in corpus['shards'])
    site.page('sequence-archive-text/index.html','Archived sequence formula text','<h1>Archived formula text</h1><p><a href="../sequence-library.html#archived-formulas">Search and inspect in the sequence workspace</a></p><p>547,653 literal %F lines on 193,545 labels from the recovered Stage22 database. These include attribution and continuation lines. They are not a count of distinct formulas or proofs. Parsing and lexical notation tags establish no mathematical identity.</p><p>Offsets are decimal strings, including integers larger than JavaScript can represent exactly. A missing second offset remains null. Terms, programs and complete original .seq records are not reconstructed by this projection.</p><p><a download href="../'+ARCHIVE+'">Complete reader, provenance and audit packet (ZIP)</a> · <a href="manifest.json">Database pin, projection, attribution and shard hashes</a></p><p>Each source line is bound by the exact database SHA-256 and its A-number / physical line. Browser requests use the immutable GitHub source revision and verify both gzip and decoded hashes. A-number lookup loads one shard; full text search loads about 19.6 MiB in a cancellable worker.</p><p>OEIS Foundation and contributors, <a href="https://creativecommons.org/licenses/by-sa/4.0/">CC BY-SA 4.0</a>. Archived text and names are adaptations of <a href="https://github.com/oeis/oeisdata">oeisdata</a>. Original attribution in each line is retained. Source identity remains CONDITIONAL.</p><h2>Read without JavaScript</h2><p>Download the complete packet and run <code>python src/query_archive.py A000045</code>, or decompress one range below as UTF-8 JSON. These downloads retain all literal lines and the provenance sidecar.</p><ul>'+rows+'</ul>')
    return {'manifest_url':corpus['base_url']+'manifest.json' if public else 'sequence-archive-text/manifest.json','manifest_sha256':hashlib.sha256(source_manifest if public else raw).hexdigest(),'reader_gzip_bytes':corpus['reader_gzip_bytes'],'formula_lines':corpus['formula_lines'],'labels':corpus['formula_bearing_labels']}

def panel(metadata):
    return '''<section id="archived-formulas" data-manifest="'''+html.escape(metadata['manifest_url'],quote=True)+'''" data-sha="'''+metadata['manifest_sha256']+'''"><h2>Search archived formula text</h2><p>547,653 literal source lines on 193,545 labels, including attribution and continuation lines. A-number lookup loads one authenticated shard. A full text search loads about 19.6 MiB from the pinned GitHub source in a worker; you can cancel it.</p><form id="af-form" hidden><label for="af-query">A-number, archived name, or literal formula text<input id="af-query" type="search" maxlength="200" placeholder="A45, Fibonacci, or binomial"></label><div class="uws-actions"><button>Search archived text</button><button id="af-cancel" type="button" disabled>Cancel search</button></div></form><p id="af-status" role="status" aria-live="polite">Enter an A-number for one-shard lookup, or start a full text search. Text is displayed literally and is never executed.</p><ol id="af-results"></ol><div class="uws-actions"><button type="button" id="af-previous" hidden>Previous 50 lines</button><button type="button" id="af-more" hidden>Next 50 lines</button></div><p><a href="sequence-archive-text/index.html">Static downloads, attribution and exact source hashes</a>. Parser success and notation tags are not proof. These archived lines are separate from the 7,126 interactive formula representations and the billion-scale endpoint predicates.</p></section>'''
