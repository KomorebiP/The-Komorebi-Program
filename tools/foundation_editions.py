"""Publish the reading set alongside the original, receipt-bound documents."""
from hashlib import sha256
from html import escape
import json
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

INPUT = 'publication/foundations'
READER = 'downloads/Komorebi_Foundations_16_PDFs.zip'
SOURCES = 'downloads/Komorebi_Foundations_Sources.zip'
COLLECTION = 'downloads/Realization_Calculus.pdf'
BASELINE = 'books/baseline/Realization_Calculus.pdf'


def checked(path, digest):
    data = path.read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError('Changed foundations file: ' + str(path))
    return data


def write_archive(target, files, sums):
    """Check every member against the release inventory. Never extract input paths."""
    inventory = dict(line.split('  ', 1)[::-1] for line in sums[1].decode().splitlines())
    if files.keys() != inventory.keys():
        raise ValueError('Unexpected foundations inventory')
    target.parent.mkdir(exist_ok=True, parents=True)
    with ZipFile(target, 'w') as out:
        for name in sorted(files) + ['SHA256SUMS.txt']:
            timestamp, raw = sums if name == 'SHA256SUMS.txt' else files[name]
            if name != 'SHA256SUMS.txt' and sha256(raw).hexdigest() != inventory[name]:
                raise ValueError('Unverified archive member: ' + name)
            info = ZipInfo(name, tuple(timestamp))
            info.create_system = 0
            info.external_attr = (0o600 if name == 'SHA256SUMS.txt' else 0o100666) << 16
            out.writestr(info, raw, compress_type=ZIP_DEFLATED, compresslevel=5)


def assemble(root, output):
    source = root / INPUT
    meta = json.loads((source / 'editions.json').read_bytes())
    rows = meta['editions']
    if len({r['work'] for r in rows}) != 16 or len(rows) != 16:
        raise ValueError('Expected sixteen distinct works')
    full = {}
    for name, digest in meta['inputs_sha256'].items():
        checked(source / name, digest)
        with ZipFile(source / name) as z:
            for item in z.infolist():
                if item.filename in full:
                    raise ValueError('Repeated archive member')
                full[item.filename] = (item.date_time, z.read(item))
    original = root / 'monographs/realization-calculus/output/Realization_Calculus.pdf'
    full[BASELINE] = meta['baseline_date_time'], checked(original, meta['baseline_sha256'])
    source_sums = full.pop('SHA256SUMS.txt')
    write_archive(output / SOURCES, full, source_sums)
    reader = {n.removeprefix('reader/'): value for n, value in full.items() if n.startswith('reader/')}
    expected = json.loads(reader['editions.json'][1])
    for row, record in zip(rows, expected, strict=True):
        if any(row[key] != value for key, value in record.items()):
            raise ValueError('Edition differs from the offline index')
        name = row['file']
        raw = (full['papers/pdf/' + name][1] if row['id'] == 'I'
               else checked(source / name, row['sha256']))
        if not raw.startswith(b'%PDF-') or sha256(raw).hexdigest() != row['sha256']:
            raise ValueError('Invalid reading PDF: ' + name)
        if reader['pdf/' + name + '.license'][1] != (source / (name + '.license')).read_bytes():
            raise ValueError('Changed PDF notice: ' + name)
        reader['pdf/' + name] = row['date_time'], raw
        if row['id'] == 'I':
            continue
        row['file_url'] = (COLLECTION if row['id'] == 'RC' else
                           'documents/files/' + row['sha256'] + '/' + name)
        dest = output / row['file_url']
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(raw)
    sums = ''.join(sha256(reader[n][1]).hexdigest() + '  ' + n + '\n' for n in sorted(reader))
    write_archive(output / READER, reader, (meta['reader_date_time'], sums.encode()))
    return rows


def download_links(page, rel):
    return (f'<a class="button" href="{rel(READER, page)}" download>All 16 PDFs and offline index</a> '
            f'<a href="{rel(SOURCES, page)}" download>Sources and verification files</a>')


def pdf_routes(site, record, label='Read PDF'):
    """Expand only the exact original reader route, never a guide or a page citation."""
    if not record:
        return []
    edition = getattr(site, 'foundations', {}).get(record['work'])
    if edition and record['url'] == edition['original'] and edition['url'] != edition['original']:
        return [('Read PDF', edition['url']), ('Original PDF', record['url'])]
    return [(label, record['url'])]


def pdf_list(site, records, page):
    return ''.join(f'<li><a href="{escape(site.rel(url, page))}">{escape(label)}</a></li>'
                   for record in records for label, url in pdf_routes(site, record, record['title']))


def reading_links(site, page, content):
    """Pair the plain PDF links in rendered Markdown without editing source files."""
    if '>PDF</a>' not in content and '>Read PDF</a>' not in content:
        return content
    for edition in getattr(site, 'foundations', {}).values():
        original = site.rel(edition['original'], page)
        if original not in content or edition['original'] == edition['url']:
            continue
        routes = pdf_routes(site, dict(work=edition['work'], url=edition['original']))
        pair = ' · '.join(f'<a href="{escape(site.rel(url, page))}">{label}</a>' for label, url in routes)
        for label in ('Read PDF', 'PDF'):
            content = content.replace(f'<a href="{original}">{label}</a>', pair)
    return content


def publish(site):
    rows = assemble(site.root, site.output)
    site.foundations = {r['work']: r for r in rows}
    e = escape
    overview = 'foundations.html'
    body = ('<p class="eyebrow">Komorebi P. · 26 December 2026</p><h1>Foundational papers and books</h1>'
            '<p>Read the twelve papers, Sufficient Resolution and the three books together. '
            'Paper I sets the design for the series. The new editions bring worked examples, '
            'visual guides and links to the relevant arguments into the PDFs.</p>'
            '<div class="document-actions">' + download_links(overview, site.rel) + '</div>'
            '<p>Extract the PDF collection and open <strong>Index.html</strong> to search 3,903 bookmarks offline. '
            'The original editions remain available for existing citations. Page numbers here count the cover as page 1.</p>')
    for row in rows:
        work = row['work']
        original = site.reader.primary_pdf(work)
        if not original or original['sha256'] != row['original_sha256']:
            raise ValueError('Review the source edition for ' + work)
        i = row['id']
        if i in ('I', 'SR'):
            body += '<h2>' + ('Papers I–XII' if i == 'I' else 'Companion and books') + '</h2>'
        title = e(row['title'])
        prefix = ('Paper ' + i + ' · ') if work.startswith('paper-') else ''
        page = original['url'] if i == 'I' else 'foundations/' + work + '.html'
        row['url'] = page
        row['original'] = original['url']
        file = original['file_url'] if i == 'I' else row['file_url']
        row['file_url'] = file
        atlas = row['atlas']
        number = f"{row['pages']:,}"
        body += (f'<article class="work" id="{work}"><h3><a href="{page}">{prefix}{title}</a></h3>'
                 f'<p>{number} pages · <a href="{file}" download>Download PDF</a> · ')
        if i != 'RC':
            view = e(site.reader.viewer_url(row, overview, 'page=' + str(atlas)), quote=True)
            body += f'<a href="{view}">Atlas, p. {atlas}</a> · '
        body += f'<a href="collection/works/{work}.html">Work and evidence</a></p></article>'
        if i == 'I':
            continue
        # This title is site metadata used by the source reader, search, and PDF catalogue.
        original['title'] = 'Original PDF'
        local = site.rel(file, page)
        heading = (f'<nav class="breadcrumbs" aria-label="Document navigation"><a href="../{overview}">Foundations</a> / '
                   f'<a href="../collection/works/{work}.html">Work and evidence</a></nav>'
                   f'<p class="eyebrow">{prefix}Reading edition · {number} pages</p><h1>{title}</h1>')
        actions = f'<a class="button" href="{local}" download>Download PDF</a>'
        if i == 'RC':
            content = ('<p>This collected edition retains the original page positions for the twelve chapters, '
                       'the formal companions and the references. Download the 40.4 MB book for offline reading.</p>'
                       '<p>Go to PDF page 6 for the chapters, page 1,597 for the formal companions, '
                       'page 2,657 for the glossary or page 2,675 for the references.</p>')
        else:
            viewer = e(site.reader.viewer_url(row, page), quote=True)
            actions += (f'<a href="{viewer}">Expand reader</a><a href="{local}">Open PDF directly</a>'
                        f'<a href="{viewer}#page={atlas}">Atlas, p. {atlas}</a>')
            content = f'<iframe class="pdf-reader" src="{viewer}" title="{title} — reading edition" allow="fullscreen"></iframe>'
        actions += f'<a href="{site.rel(original["url"], page)}">Original PDF</a>'
        site.page(page, row['title'] + ' / Reading edition', heading +
                  '<div class="document-actions">' + actions + '</div>' + content +
                  '<p>' + download_links(page, site.rel) + '</p>')
        site.search.append(dict(title=prefix + row['title'] + ' / Reading edition',
                                group='Collection', kind='Papers and source', work_ids=[work],
                                url=page, text='Foundations PDF visual atlas worked examples ' + row['title']))
    site.page(overview, 'Foundational papers and books', body +
              '<p>These are reading editions. Each original work retains its stated hypotheses, limitations and proof status. '
              'The archives include individual licenses and checksums.</p>')
    site.search.append(dict(title='Foundational papers and books', group='Collection',
                            kind='Papers and source', work_ids=list(site.foundations), url=overview,
                            text='Download all sixteen PDFs and sources. Searchable offline index of the foundational papers and books.'))
