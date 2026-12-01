"""Static access map for the main sequence workspace. Author: Komorebi P.

Links are relative to sequence-library.html. Original editions and their
counting units are retained; this view adds no source or mathematical claim.
"""
from html import escape


def _link(label, href, download=False):
    return '<a' + (' download' if download else '') + ' href="' + escape(href, quote=True) + '">' + escape(label) + '</a>'


def render_access(catalogue_counts=None):
    """Return a no-JavaScript access section, capped at 8 KiB of UTF-8 HTML."""
    rows = [
        ('Interactive catalogue',
         ((f'{catalogue_counts[0]:,} records with {catalogue_counts[1]:,} formula representations. ' if catalogue_counts is not None else 'Maintained records and formula representations; current totals are in the index. ')+'Stored prefixes and representations are separate units.'),
         _link('Static record index', 'sequence-library/index.html') + ' · ' +
         _link('Index CSV', 'assets/sequence-library-index.csv', True) + ' · ' +
         _link('Representations JSON', 'assets/sequence-formulas.json', True)),
        ('Checked contextual source leads',
         '839 declarations, 826 labels; 666 parsed-expression models. OEIS identity CONDITIONAL.',
         _link('Static checked formulas', 'sequence-contextual-formulas.html') + ' · ' +
         _link('Leads JSON', 'assets/sequence-contextual-formulas.json', True)),
        ('Generalized families',
         '47 indexed family definitions; parameters and supported calculators are stated per family.',
         _link('Family directory', 'generalized-families/index.html') + ' · ' +
         _link('Definitions JSON', 'assets/sequence-generalized-data.json', True)),
        ('Graph and array formulas',
         '537 records. Record counts do not assert distinct functions or new OEIS identifications.',
         _link('Formula atlas', 'graph-formulas.html') + ' · ' +
         _link('Definitions', 'graph-formulas/definitions.html') + ' · ' +
         _link('Source manifest', 'graph-formulas/sources/manifest.json')),
        ('Coverage admissions',
         '978 browsable admission records; 89,624 labels in the full accepted coverage union. The record list is not the entire label union.',
         _link('Admission records', 'sequence-coverage.html#coverage-records') + ' · ' +
         _link('Records JSON', 'sequence-coverage/records.json', True) + ' · ' +
         _link('Current summary', 'sequence-coverage/current-summary.json')),
        ('Archived rational models',
         '41,013 model labels; 40,989 distinct aligned-local rational objects. Archived offsets are retained; source identities remain CONDITIONAL.',
         _link('Model directory', 'sequence-models/index.html') + ' · ' +
         _link('Coefficient-shard manifest', 'sequence-models/manifest.json')),
        ('Archived Stage 22 formula source',
         '547,653 literal formula rows across 193,545 labels, within the 401,918-label source population. Source/parser records only; these are not independently proved identities.',
         _link('Research archive downloads and attribution', 'sequence-archive-text/index.html') + ' · ' +
         _link('Search audit ZIP', 'downloads/komorebi-sequence-archive-navigation-san01.zip', True) + ' · ' +
         _link('SHA-256', 'sequence-archive-text/navigation-audit.json')),
        ('Typed rational-or-modular endpoint unions',
         '1,475,409,038 full-index or 1,484,507,673 eventual-tail ordered nonself label pairs. Each combines its rational scope with membership at at least one declared modulus. Full and tail are alternatives.',
         _link('Query unions', '#suq01-unions') + ' · ' + _link('Union definitions', 'sequence-union-tail/proofs.html') + ' · ' +
         _link('Exact union data', 'sequence-union-tail/global-counts.json', True)),
        ('Modular endpoint scopes',
         '1,438,179,518 ordered nonself label pairs at at least one of 16 declared moduli; 984,131,333 at modulus 900. This does not assert simultaneous validity or exact integer equality.',
         _link('Per-modulus overlaps', 'sequence-overlap/scope-overlaps.json', True) + ' · ' +
         _link('Modular union data', 'sequence-union-tail/global-counts.json', True)),
    ]
    table_rows = ''.join('<tr><th scope="row">' + escape(title) + '</th><td>' + escape(scope) + '</td><td>' + links + '</td></tr>' for title, scope, links in rows)
    audits = [
        ('UWS-01', 'Workspace indexes and certificate checks',
         'sequence-workspace/proofs.html', 'sequence-workspace/metadata.json',
         'downloads/komorebi-sequence-workspace-uws01.zip', 'sequence-workspace/archive.json'),
        ('KPA-01', 'Independent parser audit of 133 KCE-03 declarations',
         'sequence-coverage/parser-audit.html', 'sequence-coverage/parser-audit.json',
         'downloads/komorebi-source-parser-audit-kpa01.zip', None),
        ('KCE-03', 'Current coverage construction and source guards',
         'sequence-coverage/proofs.html', 'sequence-coverage/current-summary.json',
         'downloads/komorebi-quadratic-source-coverage-kce03.zip', None),
        ('SINS-01', 'Exact archived model inspection',
         'sequence-models/proofs.html', 'sequence-models/manifest.json',
         'downloads/komorebi-sequence-inspector-sins01.zip', 'sequence-models/archive.json'),
        ('SHUB-01', 'Inherited rational and congruence census scopes',
         'sequence-federation/proofs.html', 'sequence-federation/inventory.json',
         'downloads/komorebi-sequence-library-federation-shub01.zip', 'sequence-federation/archive.json'),
        ('SOV-01', 'Per-modulus intersections and full-index constructions',
         'sequence-overlap/proofs.html', 'sequence-overlap/scope-overlaps.json',
         'downloads/komorebi-sequence-overlap-construction-sov01.zip', 'sequence-overlap/archive.json'),
        ('SUT-01', 'Deduplicated modular union and certified tail DATA',
         'sequence-union-tail/proofs.html', 'sequence-union-tail/global-counts.json',
         'downloads/komorebi-sequence-union-tail-sut01.zip', 'sequence-union-tail/archive.json'),
        ('SBC-01', 'Bounded browser construction and independent checking',
         'sequence-constructor/proofs.html', 'sequence-constructor/source-manifest.json',
         'downloads/komorebi-sequence-browser-constructor-sbc01.zip', 'sequence-constructor/archive.json'),
        ('SRB-01', 'Measured eight-word reuse codec costs',
         'sequence-reuse/proofs.html', 'sequence-reuse/benchmark.json',
         'downloads/komorebi-sequence-reuse-benchmark-srb01.zip', 'sequence-reuse/archive.json'),
    ]
    entries = []
    for code, title, proof, data, archive, hashes in audits:
        links = [_link('Proofs and limits', proof), _link('Data / metadata', data), _link('Audit ZIP', archive, True)]
        if hashes:
            links.append(_link('ZIP hash', hashes))
        entries.append('<li><strong>' + escape(code) + '</strong> — ' + escape(title) + '. ' + ' · '.join(links) + '</li>')
    content = (
        '<section id="sequence-access" class="sequence-hub" aria-labelledby="sequence-access-title">'
        '<h2 id="sequence-access-title">Sources &amp; downloads</h2>'
        '<p>Records, source rows, labels, objects and endpoint pairs count different, overlapping sets. Do not add their totals.</p>'
        '<p>Scroll the table horizontally; keyboard users can focus it and use arrow keys.</p>'
        '<div class="sh-scroll" tabindex="0" role="region" aria-label="Sequence collections, counting units and static access">'
        '<table><caption>Available sequence records and scoped research data</caption><thead><tr>'
        '<th scope="col">Collection / scope</th><th scope="col">What is counted</th><th scope="col">Open or download</th>'
        '</tr></thead><tbody>' + table_rows + '</tbody></table></div>'
        '<details id="sequence-access-audits"><summary>Proofs, audit packets and exact data</summary><ul>' + ''.join(entries) + '</ul>'
        '<p>' + _link('Current federated count inventory', 'sequence-federation/current-inventory.json') + '.</p>'
        '<p>Preserved KCE-02: ' + _link('Earlier coverage summary', 'sequence-coverage/summary.json') + ' · ' +
        _link('845-record audit ZIP', 'downloads/komorebi-restored-source-coverage-kce02.zip', True) + '.</p>'
        '<p>KPA-01 audits its declared range. Algebraic certificates, finite checks and source identity are separate. Bounded failures do not prove impossibility.</p></details>'
        '<p>Archived OEIS text and names: ' + _link('OEIS Foundation Inc. and contributors', 'https://oeis.org/') + ', ' +
        _link('CC BY-SA 4.0', 'https://creativecommons.org/licenses/by-sa/4.0/') +
        '. Linked records retain attributions, offsets and hashes. No new OEIS admissions.</p></section>'
    )
    if len(content.encode('utf-8')) > 8192:
        raise ValueError('Sequence access markup exceeds the 8 KiB budget')
    return content
