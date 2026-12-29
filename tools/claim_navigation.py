"""Index explicit manuscript statements without inferring proof or Lean coverage.

Only literal TeX inputs and named environments are read. TeX is never executed.
Paper I keeps its separately transcribed correspondence records.
"""
import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import posixpath
import re

KINDS = ('theorem', 'lemma', 'proposition', 'corollary', 'definition', 'boundary',
         'conjecture', 'statement', 'standardfact', 'classicalinput', 'classical',
         'certificate', 'numericalcertificate', 'construction')
ENV = re.compile(r'\\begin\{('+'|'.join(KINDS)+r')\}')
ROMANS = 'i ii iii iv v vi vii viii ix x xi xii'.split()
PAPERS = ['paper-'+n for n in ROMANS]
SCOPE = ('Indexed from the written manuscript. A nearby proof block is a reading location, '
         'not a correctness assessment. Lean correspondence for individual claims has not been transcribed '
         'for this index. Consult the paper’s formal guide and evidence for its recorded scope.')


def clean_tex(text):
    """Mask comments and literal examples while preserving source offsets."""
    mask = lambda m: ''.join('\n' if c == '\n' else ' ' for c in m[0])
    text = re.sub(r'(?<!\\)%[^\n]*', mask, text)
    return re.sub(r'\\begin\{(verbatim|Verbatim|lstlisting|minted)\}.*?\\end\{\1\}',
                  mask, text, flags=re.S)


def plain_tex(text):
    text = re.sub(r'\\(?:label|index)\{[^{}]*\}', '', text)
    text = re.sub(r'\\(?:begin|end)\{[^{}]*\}', ' ', text)
    text = re.sub(r'\\(?:textbf|textit|emph|mathrm|mathbf|mathbb|mathcal|operatorname|text|textrm)\b', '', text)
    text = re.sub(r'\\([a-zA-Z]+)', r' \1 ', text)
    text = text.replace('~', ' ').replace('---', ' ').replace('--', ' ')
    return ' '.join(text.translate(str.maketrans('', '', '{}$\\')).split())


def optional_title(text, start):
    pos = start
    while pos < len(text) and text[pos].isspace():
        pos += 1
    if pos == len(text) or text[pos] != '[':
        return '', start
    begin = pos + 1
    braces = 0
    pos += 1
    while pos < len(text):
        c = text[pos]
        if pos and text[pos-1] == '\\':
            pos += 1
            continue
        if c == '{': braces += 1
        elif c == '}': braces -= 1
        elif c == ']' and braces == 0:
            return text[begin:pos], pos + 1
        pos += 1
    raise ValueError('Unclosed statement title')


def statements(text, path, work, sha256):
    clean = clean_tex(text)
    result = []
    for match in ENV.finditer(clean):
        kind = match[1]
        title, start = optional_title(clean, match.end())
        end = clean.find('\\end{'+kind+'}', start)
        if end < 0:
            raise ValueError('Unclosed '+kind+' in '+path)
        body = clean[start:end]
        labels = re.findall(r'\\label\{([^{}]+)\}', body)
        line = clean.count('\n', 0, match.start()) + 1
        identity = labels[0] if labels else PurePosixPath(path).stem+'-L'+str(line)
        identifier = work+'-'+re.sub(r'[^a-zA-Z0-9_.-]+', '-', identity)
        tail_start = end + len('\\end{'+kind+'}')
        # Do not guess which claim a later proof belongs to.
        proof = re.match(r'\s*(?:\\label\{[^{}]*\}\s*)*\\begin\{proof\}', clean[tail_start:])
        proof_line = None
        if proof:
            at = tail_start + proof[0].rfind('\\begin{proof}')
            proof_line = clean.count('\n', 0, at) + 1
        result.append(dict(id=identifier, work_id=work,
                           title=plain_tex(title) or kind.capitalize()+': '+(labels[0] if labels else 'line '+str(line)),
                           kind=kind, status='written_statement', scope=SCOPE,
                           labels=labels, statement_path=path, statement_line=line,
                           proof_line=proof_line, source_sha256=sha256, lean=[],
                           search_text=plain_tex(body)))
    return result


def read_source(root, cache, path, entry):
    local = root/path
    raw = local.read_bytes() if local.is_file() else (cache/'blobs'/entry['git_blob_sha1']).read_bytes()
    if hashlib.sha256(raw).hexdigest() != entry['sha256']:
        raise ValueError('Source receipt mismatch: '+path)
    return raw.decode('utf-8-sig')


def manuscript_sources(root, cache, entrypoint, owned):
    """Follow literal inputs in order, using the main document's working directory."""
    found = {}
    base = posixpath.dirname(entrypoint)
    def visit(path):
        if path in found:
            return
        text = read_source(root, cache, path, owned[path])
        found[path] = text
        for name in re.findall(r'\\(?:input|include)\s*\{([^{}]+)\}', clean_tex(text)):
            if '\\' in name or '#' in name:
                continue
            name = name if PurePosixPath(name).suffix else name+'.tex'
            candidates = [posixpath.normpath(posixpath.join(folder, name))
                          for folder in (base, posixpath.dirname(path))]
            target = next((p for p in candidates if p in owned), None)
            if target and target.endswith('.tex'):
                visit(target)
    visit(entrypoint)
    return found


def generate(root, cache):
    old = json.loads((root/'manifests/claim-navigation.json').read_bytes())
    first = [r for r in old['records'] if r.get('work_id', 'paper-i') == 'paper-i']
    first = [{**r, 'work_id':'paper-i'} for r in first]
    resources = json.loads((root/'manifests/browse-resources.json').read_bytes())['components']
    data = dict(schema=2, source_revision=old['source_revision'],
                scope='Reading locations for all 12 core papers. No new proof review or Lean execution.',
                sources=[s for s in old['sources'] if s['path'].startswith('papers/paper-i/')],
                works=[], records=first)
    for work in PAPERS:
        c = next(c for c in resources if c['id'] == work)
        receipt = json.loads((root/('manifests/source-imports/'+work+'.json')).read_bytes())
        owned = {c['destination']+'/'+f['path']:f for f in receipt['files']}
        entrypoint = next(r['path'] for r in c['resources'] if r['kind'] == 'text')
        if work == 'paper-ix':
            entrypoint = 'sources/main/Paper_IX_Traditional_Final.tex'
        entrypoint = c['destination']+'/'+entrypoint
        data['works'].append(dict(id=work, entrypoint=entrypoint,
                                  mode='correspondence' if work == 'paper-i' else 'manuscript'))
        if work == 'paper-i':
            continue
        sources = manuscript_sources(root, cache, entrypoint, owned)
        for path, text in sources.items():
            data['sources'].append(dict(path=path, git_blob_sha1=owned[path]['git_blob_sha1']))
            data['records'].extend(statements(text, path, work, owned[path]['sha256']))
    ids = set()
    for row in data['records']:
        # Repeated labels in retained appendices get a stable path suffix.
        if row['id'].lower() in ids:
            row['id'] += '-'+hashlib.sha256((row['statement_path']+':'+str(row['statement_line'])).encode()).hexdigest()[:8]
        assert row['id'].lower() not in ids
        ids.add(row['id'].lower())
    return data


def validate_claims(root, known_paths):
    data = json.loads((root/'manifests/claim-navigation.json').read_bytes())
    assert data['schema'] == 2
    assert [w['id'] for w in data['works']] == PAPERS
    sources = {}
    owners = {}
    for work in PAPERS:
        receipt = json.loads((root/('manifests/source-imports/'+work+'.json')).read_bytes())
        for f in receipt['files']:
            p = receipt['destination']+'/'+f['path']
            sources[p] = f
            owners[p] = work
    bound = set()
    for source in data['sources']:
        path = source['path']
        assert path in known_paths and source['git_blob_sha1'] == sources[path]['git_blob_sha1']
        bound.add(path)
    ids = set()
    counts = {p:0 for p in PAPERS}
    for row in data['records']:
        assert row['id'].lower() not in ids
        ids.add(row['id'].lower())
        path = row['statement_path']
        assert path in known_paths and owners[path] == row['work_id']
        assert sources[path]['sha256'] == row['source_sha256']
        assert type(row['statement_line']) is int and row['statement_line'] > 0
        assert row['proof_line'] is None or type(row['proof_line']) is int and row['proof_line'] > 0
        if row['work_id'] != 'paper-i':
            assert path in bound and row['status'] == 'written_statement' and row['lean'] == []
        counts[row['work_id']] += 1
        for d in row['lean']:
            if d['path']:
                assert d['path'] in known_paths and d['git_blob_sha1'] == sources[d['path']]['git_blob_sha1']
    assert all(counts.values())
    return data


def render_claim_index(site):
    """Generate an overview and 12 complete paper-specific claim directories."""
    import html
    from urllib.parse import urlsplit
    from readable_chapters import readable_url, BOOKS
    from foundation_editions import pdf_routes
    from side_reader import pair_link
    e = html.escape
    records = site.claims['records']
    works = site.claims['works']
    labels = {'standardfact':'Standard fact', 'classicalinput':'Classical input',
              'classical':'Classical input', 'numericalcertificate':'Numerical certificate'}
    name = lambda k: labels.get(k, k.replace('_', ' ').capitalize())
    filter_kind = lambda k: 'classical' if k == 'classicalinput' else k
    paper_page = lambda wid: 'claims/' + wid + '.html'
    counts = {wid:sum(r['work_id'] == wid for r in records) for wid in PAPERS}
    proof_search = {}

    overview = (
        '<header class="claim-intro"><p class="eyebrow">Core paper index</p>'
        '<h1>Claims and written statements</h1>'
        '<p class="lede">Browse the statements of all 12 core papers. Each paper has its own '
        'searchable directory and routes to its source, proofs, Lean guides, and evidence.</p>'
        '<details class="claim-index-scope"><summary>What these records mean</summary>'
        '<p>Paper I retains its 108 correspondence records, including 69 labeled covered '
        'by that source. Papers II through XII index manuscript statement blocks. '
        'These are reading locations, not independent proof reviews or per-statement '
        'Lean coverage assessments.</p></details></header>'
        '<section class="claim-directory-search"><h2>Search all claims</h2>'
        '<form id="claim-filters" action="search.html" method="get" role="search">'
        '<label for="claim-global-query">Statement, source label, or Lean name</label>'
        '<div class="claim-search-row"><input id="claim-global-query" name="q" type="search" '
        'placeholder="For example, seed rank or automorphy">'
        '<input type="hidden" name="type" value="Claims">'
        '<button type="submit">Search claims</button></div></form>'
        '<p class="status">Results open directly on the corresponding paper page.</p></section>'
        '<h2 id="core-papers">Choose a core paper</h2>'
        '<nav class="paper-jumps claim-paper-grid" aria-label="Choose a core paper">'
    )
    for work in works:
        wid = work['id']
        title = site.components[wid]['title'].split(':', 1)[-1].strip()
        overview += (
            '<a id="' + wid + '" data-claim-paper="' + wid + '" href="' + paper_page(wid) + '">'
            '<span class="claim-paper-top"><strong>Paper ' + wid[6:].upper() + '</strong>'
            '<span>' + str(counts[wid]) + ' records</span></span>'
            '<span class="claim-paper-title">' + e(title) + '</span></a>'
        )
    overview += (
        '</nav><p class="status">Older claim links are preserved below and open '
        'the corresponding paper index.</p>'
        '<details class="claim-legacy-index" id="legacy-claim-links">'
        '<summary>Individual claim links from earlier editions</summary>'
        '<p>These compact links preserve previously shared references.</p>'
        '<div class="claim-legacy-grid">'
    )
    for row in records:
        ident = row['id'].lower()
        dest = paper_page(row['work_id']) + '#' + ident
        overview += ('<a class="claim-legacy-link" id="' + ident + '" href="' +
                     dest + '">' + e(row['title']) + '</a>')
    overview += (
        '</div></details><p><a href="collection/CLAIM_LINKS.html">Index scope and other works</a>'
        ' · <a href="collection/GLOSSARY.html">Glossary</a>'
        ' · <a href="search.html?type=Claims">Search the claim index</a></p>'
    )
    site.page('claims.html', 'Claims and written statements', overview)

    pager = (
        '<nav class="claim-pager" aria-label="Claim result pages" hidden>'
        '<button type="button" data-claim-step="-1">Previous</button>'
        '<span data-claim-page-status>Page 1</span>'
        '<button type="button" data-claim-step="1">Next</button></nav>'
    )
    for position, work in enumerate(works):
        wid = work['id']
        page_path = paper_page(wid)
        rel = lambda url: site.rel(url, page_path)
        title = site.components[wid]['title']
        hub = rel('collection/works/' + wid + '.html')
        rows = [r for r in records if r['work_id'] == wid]
        pdfs = pdf_routes(site, site.reader.primary_pdf(wid))
        formal = next(c for c in site.registry['components'] if c['id'] == wid)
        guide = next((site.reader.resolve(
            site.components[wid]['destination'] + '/' + resource['path'], page_path)
            for resource in formal['resources'] if resource['kind'] == 'formal_guide'), None)
        search_paper = rel('search.html') + '?work=' + wid
        def paired_target(target):
            """Convert page-relative source routes to the site-root paths used by the paired reader."""
            parts = urlsplit(target)
            assert not parts.scheme and not parts.netloc and not parts.query
            return (posixpath.normpath(posixpath.join('claims',parts.path)) +
                    ('#'+parts.fragment if parts.fragment else ''))
        neighbor = []
        if position:
            previous = works[position-1]['id']
            neighbor.append('<a href="' + rel(paper_page(previous)) + '">Previous: Paper ' +
                            previous[6:].upper() + '</a>')
        if position + 1 < len(works):
            following = works[position+1]['id']
            neighbor.append('<a href="' + rel(paper_page(following)) + '">Next: Paper ' +
                            following[6:].upper() + '</a>')
        body = (
            '<nav class="claim-paper-breadcrumb"><a href="' + rel('claims.html') +
            '">All papers</a></nav><header class="claim-paper-heading">'
            '<p class="eyebrow">Core paper claims</p><h1>' + e(title) + '</h1>'
            '<p>' + str(len(rows)) + ' ' +
            ('correspondence records' if work['mode'] == 'correspondence'
             else 'written statement records') +
            '. Search the records or follow the paper’s reading routes.</p></header>'
            '<nav class="claim-paper-neighbors" aria-label="Adjacent papers">' +
            ''.join(neighbor) + '</nav>'
            '<details class="claim-paper-tools"><summary>Paper sources, guides, and evidence</summary>'
            '<nav class="document-routes" aria-label="Reading routes for Paper ' +
            wid[6:].upper() + '">'
        )
        routes = [(label, rel(url)) for label, url in pdfs] + [
            ('Paper overview',hub),
            ('Lean guide',guide or hub+'#lean'),
            ('Inspect Lean',rel('lean/'+wid+'/index.html')),
            ('Lean coverage',hub+'#lean'), ('Code',hub+'#code'),
            ('Evidence',hub+'#evidence'),
            ('Worked examples',hub+'#worked-examples-for-this-work')
        ]
        if wid in BOOKS: routes.insert(0,('Read chapters',rel(BOOKS[wid]['index'])))
        body += ''.join('<a href="'+url+'">'+label+'</a>' for label,url in routes)
        body += (
            '<a href="'+hub+'#written-proofs">Written proofs</a>'
            '<a href="'+search_paper+'">Search this paper</a></nav>'
            '<p class="status">' +
            ('A recorded Lean module does not imply full formalization of this paper.'
             if work['mode'] == 'correspondence' else
             'Statement types follow the manuscript. Lean mappings for individual '
             'claims are not assigned by this index.') +
            '</p></details>'
            '<section id="claim-browser" class="claim-browser" aria-labelledby="claim-browser-title">'
            '<h2 id="claim-browser-title">Find a statement in this paper</h2>'
            '<form id="claim-filters" class="filters claim-filter-grid claim-paper-filters">'
            '<input type="hidden" id="claim-paper" value="">'
            '<div class="claim-filter-query"><label for="claim-query">Keywords</label>'
            '<input id="claim-query" name="q" type="search" '
            'placeholder="Title, label, statement text, or Lean name" aria-describedby="claim-help">'
            '<p id="claim-help" class="status">The URL preserves filters and result pages.</p></div>'
            '<div><label for="claim-kind">Statement type</label>'
            '<select id="claim-kind" name="kind"><option value="">All types</option>'
        )
        body += ''.join('<option value="'+k+'">'+name(k)+'</option>'
                        for k in sorted({filter_kind(r['kind']) for r in rows}))
        body += (
            '</select></div><div><label for="claim-size">Results per page</label>'
            '<select id="claim-size" name="size"><option value="20">20</option>'
            '<option value="40">40</option><option value="80">80</option></select></div>'
            '<button class="claim-clear" type="reset">Clear filters</button></form>'
            '<p id="claim-count" role="status" aria-live="polite">'+str(len(rows))+
            ' records in this paper</p>'
            '<p id="claim-empty" hidden>No matching statements. '
            'Try fewer words or clear the filters.</p>'
            '<noscript><p>All records are shown without JavaScript. '
            'Expand an entry for source links.</p></noscript></section>'+pager+
            '<section class="claim-section" data-paper="'+wid+
            '" aria-labelledby="'+wid+'"><h2 id="'+wid+
            '" tabindex="-1">Statement records</h2>'
        )
        for row in rows:
            identifier = row['id'].lower()
            statement = site.reader.resolve(row['statement_path'],page_path,
                                            'L'+str(row['statement_line']))
            proof = (site.reader.resolve(row['statement_path'],page_path,
                                         'L'+str(row['proof_line']))
                     if row['proof_line'] else None)
            assert statement
            search = ' '.join([
                row['id'],row['title'],row['kind'],row['status'],row['scope'],
                title,'Paper '+str(PAPERS.index(wid)+1),' '.join(row.get('labels',[])),
                row.get('search_text',''),' '.join(d['name'] for d in row['lean'])
            ])
            site.search.append(dict(
                title=title.split(':')[0]+' / '+row['title'],group='Collection',
                kind='Claims',work_ids=[wid],url=page_path+'#'+identifier,
                text=search,preview=row.get('search_text') or row['scope']))
            if proof:
                # The claims-page link is relative to claims/paper-N.html.
                # Global search URLs must instead be relative to search.html,
                # at the publication root. Do not put "../read/..." in the
                # search catalogue: it escapes the GitHub Pages project path.
                search_proof=site.reader.resolve(row['statement_path'],'search.html',
                                                 'L'+str(row['proof_line']))
                if not search_proof:
                    raise ValueError('Missing canonical proof search target: '+row['id'])
                if search_proof not in proof_search:
                    proof_search[search_proof] = dict(
                        title=title.split(':')[0]+' / Proof: '+row['title'],
                        group='Collection',kind='Written proofs',work_ids=[wid],
                        url=search_proof,text=search,
                        preview='Written proof location for '+row['title']+'. '+
                                (row.get('search_text') or row['scope']))
                else: proof_search[search_proof]['text'] += ' '+search
            meta = [name(row['kind']),
                    'Proof link indexed' if proof else 'No proof link indexed']
            if row['lean']: meta.append(str(len(row['lean']))+' mapped Lean declarations')
            if wid == 'paper-i': meta.append('Source: '+row['status'])
            body += (
                '<article class="claim" id="'+identifier+'" data-paper="'+wid+
                '" data-kind="'+filter_kind(row['kind'])+'" data-search="'+
                e(search,quote=True)+'"><details class="claim-record">'
                '<summary><strong class="claim-title">'+e(row['title'])+
                '</strong><span class="claim-meta">'+e(' · '.join(meta))+
                '</span></summary><div class="claim-body">'
                '<p class="claim-record-id"><a href="#'+identifier+
                '" aria-label="Permanent link to '+e(row['title'],quote=True)+
                '">Link to this record</a> · <code>'+e(row['id'])+'</code></p>'
            )
            if wid == 'paper-i': body += '<p>'+e(row['scope'])+'</p>'
            if row.get('labels'):
                body += '<p class="status">Source labels: '+e(', '.join(row['labels']))+'</p>'
            body += '<p><a href="'+statement+'">Written statement</a>'+(
                ' · <a href="'+proof+'">'+
                ('Written proof' if wid == 'paper-i' else 'Following proof block')+'</a>'
                if proof else ' · No separate proof block indexed')+'</p>'
            readable = readable_url(row['statement_path'],row['statement_line'])
            readable_proof = (readable_url(row['statement_path'],row['proof_line'])
                              if proof else None)
            if readable:
                body += '<p><a href="'+rel(readable)+'">Read formatted statement</a>'+(
                    ' · <a href="'+rel(readable_proof)+'">Read formatted proof</a>'
                    if readable_proof else '')+'</p>'
            if proof:
                body += '<p>'+pair_link(readable or paired_target(statement),
                                       readable_proof or paired_target(proof),
                                       page_path)+'</p>'
            if row['lean']:
                body += '<details><summary>'+str(len(row['lean']))+\
                        ' recorded Lean declarations</summary><ul>'
                for declaration in row['lean']:
                    url = (site.reader.resolve(declaration['path'],page_path)
                           if declaration['path'] else None)
                    label = '<code>'+e(declaration['name'])+'</code>'
                    body += '<li>'+(
                        '<a href="'+url+'">'+label+'</a> · '+
                        pair_link(readable or paired_target(statement),paired_target(url),
                                  page_path,'Read statement beside this module')
                        if url else label+' (source location not recorded)')+'</li>'
                body += '</ul></details>'
            else:
                body += '<p class="status">'+(
                    'No declaration mapping recorded for this entry.' if wid == 'paper-i'
                    else 'Lean mapping for this statement has not been transcribed here.')+'</p>'
            body += '<p class="claim-return"><a href="#claim-browser">Back to filters</a></p></div></details></article>'
        body += (
            '</section>'+pager+'<p class="claim-paper-footer">'
            '<a href="'+rel('claims.html')+'">Back to all 12 papers</a> · '
            '<a href="'+search_paper+'">Search this paper across the site</a></p>'
        )
        site.page(page_path,'Claims · '+title,body)
    site.search.extend(proof_search.values())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument('--source-cache', type=Path)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    path = args.root/'manifests/claim-navigation.json'
    data = generate(args.root, args.source_cache)
    output = json.dumps(data, ensure_ascii=False, indent=2)+'\n'
    if args.check:
        if path.read_text(encoding='utf-8') != output:
            raise SystemExit('Claim navigation differs from the bound manuscript sources')
    else:
        path.write_text(output, encoding='utf-8', newline='\n')
    print(json.dumps({w['id']:sum(r['work_id']==w['id'] for r in data['records']) for w in data['works']}))


if __name__ == '__main__':
    main()
