"""SRB-01 frozen eight-word reuse benchmark publisher. Author: Komorebi P."""
import hashlib
import html
import json
from pathlib import PurePosixPath
import re
import zipfile

EDITION = 'research/sequence-reuse-benchmark-2026-11-30'
ARCHIVE = 'downloads/komorebi-sequence-reuse-benchmark-srb01.zip'
BENCHMARK = 'results/benchmark-v1/benchmark.json'
PREFIXES = (1, 8, 32, 128, 256, 512)
CONTEXTS = ('standalone', 'source-preloaded')
CONTEXT_NAMES = {'standalone': 'Standalone', 'source-preloaded': 'Source-preloaded'}
COMPONENTS = ('sources', 'bank', 'targets', 'tasks', 'other_envelope')
COST_FIELDS = COMPONENTS + ('bundle_bytes', 'support_bytes', 'common_input_bytes', 'complete_logical_bytes')


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def escaped(value):
    return html.escape(str(value), quote=True)


def number(value):
    return format(value, ',')


def signed(value):
    return format(value, '+,') if value else '0'


def integer(value, name, minimum=0):
    if type(value) is not int or value < minimum:
        raise ValueError('Invalid reuse benchmark integer: ' + name)
    return value


def unused_count(value):
    if type(value) is int:
        count = integer(value, 'unused_operators')
    elif isinstance(value, list) and all(isinstance(item, str) and item.startswith('SRB01:G:') for item in value):
        if len(set(value)) != len(value):
            raise ValueError('Repeated unused operator identifier')
        count = len(value)
    else:
        raise ValueError('Invalid unused operator count or identifier list')
    if count > 8:
        raise ValueError('Unused operator count exceeds the frozen eight-word bank')
    return count


def validate_cost(cost, name):
    if not isinstance(cost, dict):
        raise ValueError('Missing reuse benchmark cost: ' + name)
    for field in COST_FIELDS:
        integer(cost.get(field), name + '.' + field)
    if cost.get('support_authenticated') is not True:
        raise ValueError('Codec support is not authenticated: ' + name)
    if sum(cost[field] for field in COMPONENTS) != cost['bundle_bytes']:
        raise ValueError('Disjoint bundle costs do not sum: ' + name)
    if cost['bundle_bytes'] + cost['support_bytes'] + cost['common_input_bytes'] != cost['complete_logical_bytes']:
        raise ValueError('Complete logical cost does not sum: ' + name)


def validate_row(row, task_count=None):
    if not isinstance(row, dict) or row.get('context') not in CONTEXTS:
        raise ValueError('Unsupported reuse source context')
    prefix = integer(row.get('prefix'), 'prefix', 1)
    if integer(row.get('task_count'), 'task_count', 1) != prefix:
        raise ValueError('Task count differs from its declared prefix')
    if task_count is not None and prefix != task_count:
        raise ValueError('Wrong training or calibration task population')
    for profile in ('literal', 'bank'):
        validate_cost(row.get(profile), profile)
    literal, bank = row['literal'], row['bank']
    if literal['common_input_bytes'] != bank['common_input_bytes']:
        raise ValueError('Common input is not equally charged to both encodings')
    if row['context'] == 'standalone' and literal['common_input_bytes'] != 0:
        raise ValueError('Standalone context cannot carry preloaded common models')
    if type(row.get('savings_bytes')) is not int or row['savings_bytes'] != literal['complete_logical_bytes'] - bank['complete_logical_bytes']:
        raise ValueError('Savings must be exact literal-minus-bank complete bytes')
    for field in ('matched_tasks', 'encoded_targets', 'literal_fallbacks', 'source_references',
                  'unique_targets', 'unique_sources', 'preloaded_sources', 'restoration_bytes'):
        integer(row.get(field), field)
    if any(row[field] > prefix for field in ('matched_tasks', 'unique_targets', 'unique_sources', 'preloaded_sources')):
        raise ValueError('Task, target or source count exceeds the selected prefix')
    if row['encoded_targets'] + row['literal_fallbacks'] + row['source_references'] != row['unique_targets']:
        raise ValueError('Advance, literal and source-reference entries do not partition unique targets')
    unused_count(row.get('unused_operators'))


def validate_results(results):
    """Validate reporting arithmetic and populations, not the codec theorem."""
    if not isinstance(results, dict) or results.get('schema') != 'SRB01-benchmark-v1' or results.get('checkpoint') != 'SRB-01':
        raise ValueError('Unsupported reuse benchmark checkpoint')
    if results.get('author') != 'Komorebi P.' or results.get('source_identity') != 'CONDITIONAL' or results.get('new_oeis_labels') != 0:
        raise ValueError('Reuse benchmark source/evidence scope changed')
    if results.get('status') != 'PASS':
        raise ValueError('Reuse benchmark has no accepted finite result')
    summary = results.get('summary', {})
    for key, expected in [('training_tasks', 128), ('heldout_tasks', 512), ('calibration_tasks', 8), ('bank_size', 8)]:
        if type(summary.get(key)) is not int or summary[key] != expected:
            raise ValueError('Reuse benchmark population changed: ' + key)
    outcomes = summary.get('heldout_outcomes', {})
    for field in ('matched', 'no_match', 'unavailable'):
        integer(outcomes.get(field), 'heldout_outcomes.' + field)
    if sum(outcomes[field] for field in ('matched', 'no_match', 'unavailable')) != 512:
        raise ValueError('Held-out outcome partition does not cover all tasks')
    if not isinstance(summary.get('scope'), str) or not summary['scope']:
        raise ValueError('Reuse benchmark scope is missing')
    rows = results.get('prefixes')
    if not isinstance(rows, list):
        raise ValueError('Held-out prefixes are missing')
    keys = []
    for row in rows:
        validate_row(row)
        keys.append((row['context'], row['prefix']))
    expected = {(context, prefix) for context in CONTEXTS for prefix in PREFIXES}
    if len(keys) != len(set(keys)) or set(keys) != expected:
        raise ValueError('Expected exactly six held-out prefixes in both source contexts')
    for field, size in [('training', 128), ('calibration', 8)]:
        group = results.get(field)
        if not isinstance(group, list) or len(group) != 2:
            raise ValueError('Expected both source contexts for ' + field)
        for row in group:
            validate_row(row, size)
        if {row['context'] for row in group} != set(CONTEXTS):
            raise ValueError('Repeated or missing source context for ' + field)
    return results


def checked_packet(folder):
    """Bind the complete regular-file member set before generating any output."""
    if folder.is_symlink():
        raise ValueError('Reuse packet root must not be a symlink')
    manifest_path = folder / 'MANIFEST_SHA256.json'
    if manifest_path.is_symlink():
        raise ValueError('Reuse packet manifest must not be a symlink')
    manifest_raw = manifest_path.read_bytes()
    manifest = json.loads(manifest_raw)
    records = manifest.get('files')
    if not isinstance(records, list):
        raise ValueError('Reuse packet manifest has no file list')
    expected = {}
    for row in records:
        name = row.get('path') if isinstance(row, dict) else None
        if not isinstance(name, str) or '\\' in name or ':' in name:
            raise ValueError('Invalid reuse packet path')
        path = PurePosixPath(name)
        if path.is_absolute() or str(path) != name or '..' in path.parts or name in ('', '.', 'MANIFEST_SHA256.json'):
            raise ValueError('Unsafe reuse packet path: ' + name)
        if name in expected:
            raise ValueError('Duplicate reuse packet member: ' + name)
        if not re.fullmatch('[0-9a-f]{64}', str(row.get('sha256', ''))):
            raise ValueError('Invalid reuse packet digest: ' + name)
        integer(row.get('size_bytes'), 'manifest size')
        expected[name] = row
    present = set()
    for member in folder.rglob('*'):
        if member.is_symlink():
            raise ValueError('Reuse packet contains a symlink: ' + member.name)
        if member.is_file():
            present.add(member.relative_to(folder).as_posix())
    if set(expected) | {'MANIFEST_SHA256.json'} != present:
        raise ValueError('Reuse packet member set changed')
    raw_files = {'MANIFEST_SHA256.json': manifest_raw}
    for name, row in expected.items():
        member = (folder / name).resolve()
        if not member.is_relative_to(folder.resolve()):
            raise ValueError('Reuse packet path escapes its edition')
        raw = member.read_bytes()
        if len(raw) != row['size_bytes'] or sha(raw) != row['sha256']:
            raise ValueError('Reuse packet changed: ' + name)
        raw_files[name] = raw
    return manifest, raw_files


def exact_write(site, name, raw):
    target = site.output / name
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(raw)


def build(site):
    folder = site.root / EDITION
    manifest, files = checked_packet(folder)
    results_raw = files[BENCHMARK]
    results = validate_results(json.loads(results_raw))
    bank = json.loads(files['data/bank.json'])
    expected_bank = {}
    for gain, tag in [('-2', 'm2'), ('-1', 'm1'), ('1', 'p1'), ('2', 'p2')]:
        for shift in (1, 2):
            key = 'SRB01:G:' + tag + ':k' + str(shift)
            expected_bank[key] = dict(id=key, gain=gain, shift=shift)
    if bank != expected_bank:
        raise ValueError('Reuse benchmark bank differs from the frozen eight signed advances')
    archive = site.output / ARCHIVE
    archive.parent.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(archive, 'w', zipfile.ZIP_DEFLATED, compresslevel=9) as bundle:
        for name in sorted(files):
            info = zipfile.ZipInfo('Komorebi_Sequence_Reuse_Benchmark_SRB01/' + name, date_time=(2026, 11, 30, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            info.compress_type = zipfile.ZIP_DEFLATED
            bundle.writestr(info, files[name], compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    archive_raw = archive.read_bytes()
    metadata = dict(edition='SRB-01', author='Komorebi P.', url=ARCHIVE,
                    bytes=len(archive_raw), sha256=sha(archive_raw), source_identity='CONDITIONAL',
                    new_oeis_labels=0, benchmark_sha256=sha(results_raw),
                    benchmark_bytes=len(results_raw), bank_size=8)
    exact_write(site, 'sequence-reuse/benchmark.json', results_raw)
    exact_write(site, 'sequence-reuse/source-manifest.json', files['MANIFEST_SHA256.json'])
    exact_write(site, 'sequence-reuse/archive.json', (json.dumps(metadata, separators=(',', ':')) + '\n').encode())
    css = (site.root / 'website/assets/sequence-reuse-benchmark.css').read_bytes()
    exact_write(site, 'assets/sequence-reuse-benchmark.css', css)
    from sequence_hub import render_source
    body = ('<link rel="stylesheet" href="../assets/sequence-reuse-benchmark.css?v=' + sha(css)[:12] + '">'
            '<div class="sequence-hub"><h1>Eight signed advances: measured reuse costs</h1>'
            '<p><a href="../sequence-library.html#srb01-benchmark">Open the Connections benchmark</a> · '
            '<a download href="benchmark.json">Complete measured results (JSON)</a> · '
            '<a download href="../' + ARCHIVE + '">Download the complete replay packet</a> · '
            '<a href="archive.json">Archive hash</a></p>')
    for name in ('INTERFACE.md', 'PROOFS.md', 'PROOFS_CODEC.md', 'GAPS.md', 'README.md'):
        body += render_source(files[name].decode('utf-8'))
    site.page('sequence-reuse/proofs.html', 'Operator reuse benchmark: costs, codec and limits', body + '</div>')
    return results, metadata


def scroll_table(caption, headings, rows, name):
    head = ''.join('<th scope="col">' + escaped(text) + '</th>' for text in headings)
    body = []
    for values in rows:
        body.append('<tr>' + ''.join(('<th scope="row">' if i == 0 else '<td>') + escaped(value) + ('</th>' if i == 0 else '</td>') for i, value in enumerate(values)) + '</tr>')
    return ('<div class="srb-scroll" tabindex="0" role="region" aria-label="' + escaped(name) + '">'
            '<table><caption>' + escaped(caption) + '</caption><thead><tr>' + head + '</tr></thead>'
            '<tbody>' + ''.join(body) + '</tbody></table></div>')


def total_table(rows, caption, name):
    values = [(number(row['task_count']), number(row['literal']['complete_logical_bytes']),
               number(row['bank']['complete_logical_bytes']), signed(row['savings_bytes'])) for row in rows]
    return scroll_table(caption, ('Tasks in prefix', 'Literal bytes', 'Bank bytes', 'Savings bytes (literal − bank)'), values, name)


def cost_details(rows, context):
    values = []
    for row in rows:
        for profile, title in [('literal', 'Literal'), ('bank', 'Eight-word bank')]:
            cost = row[profile]
            values.append((number(row['prefix']), title) + tuple(number(cost[field]) for field in COST_FIELDS))
    costs = scroll_table('Disjoint bundle values, fixed support and equally charged common input; all costs are bytes.',
                         ('Tasks', 'Encoding', 'Sources value', 'Bank value', 'Targets value', 'Tasks value', 'Other envelope', 'Bundle subtotal', 'Support', 'Common input', 'Complete logical total'),
                         values, CONTEXT_NAMES[context] + ' disjoint encoding costs')
    outcomes = [(number(row['prefix']), number(row['matched_tasks']), number(row['unique_targets']),
                 number(row['encoded_targets']), number(row['literal_fallbacks']), number(row['source_references']),
                 number(row['unique_sources']), number(row['preloaded_sources']),
                 number(unused_count(row['unused_operators'])), number(row['restoration_bytes'])) for row in rows]
    return ('<details class="srb-cost-details"><summary>Disjoint costs and counted outcomes</summary>'
            '<p>Sources, bank, targets, tasks and other envelope sum to the bundle subtotal. Complete logical bytes add support and common input once. Subtotals and totals include their components; do not add them again.</p>' + costs +
            scroll_table('Repeated target requests remain tasks; advance, literal and source-reference entries partition the unique target pool.',
                         ('Tasks', 'Matched tasks', 'Unique targets', 'Advance-encoded targets', 'Literal fallbacks', 'Source references', 'Sources in bank bundle', 'Common preloaded sources', 'Unused bank entries', 'Restoration DATA bytes'),
                         outcomes, CONTEXT_NAMES[context] + ' task outcomes') +
            '<p>Restoration DATA bytes are already charged inside the target entries. A match tests only the eight declared words; a capped attempt is unavailable, not a general exclusion.</p></details>')


def panel(site, results, archive):
    validate_results(results)
    css = sha((site.root / 'website/assets/sequence-reuse-benchmark.css').read_bytes())[:12]
    final = {row['context']: row for row in results['prefixes'] if row['prefix'] == 512}
    outcomes = results['summary']['heldout_outcomes']
    content = ('<link rel="stylesheet" href="assets/sequence-reuse-benchmark.css?v=' + css + '">'
               '<details id="srb01-benchmark" class="sov-card srb-card"><summary id="srb01-heading">Eight signed advances: measured reuse costs</summary>'
               '<p>This benchmark tests the fixed grammar <code>B(n)=c·A(n+k)</code>, with <code>c ∈ {−2, −1, 1, 2}</code> and <code>k ∈ {1, 2}</code>. This is the frozen eight-entry signed-advance subset of the historical 56-operator bank. These are full-index fixed-model maps over Q; archived offsets are retained metadata.</p>'
               '<p>At the 512-task held-out prefix, complete logical savings (literal minus bank) are <strong>standalone ' + signed(final['standalone']['savings_bytes']) + ' bytes</strong> and <strong>source-preloaded ' + signed(final['source-preloaded']['savings_bytes']) + ' bytes</strong>. Negative savings mean the bank encoding costs more. These measurements concern this codec, task order and source context; they do not establish unrestricted compression.</p>'
               '<p>All 512 held-out tasks are retained: ' + number(outcomes['matched']) + ' matched, ' + number(outcomes['no_match']) + ' had no exact match in the eight-word grammar, and ' + number(outcomes['unavailable']) + ' were unavailable at the declared bounds. Source identity remains <strong>CONDITIONAL</strong>; this edition adds no OEIS labels.</p>'
               '<p class="srb-scroll-help">On narrow screens, focus a table and use the arrow keys, or scroll horizontally, to inspect every column.</p>')
    for context in CONTEXTS:
        rows = sorted((row for row in results['prefixes'] if row['context'] == context), key=lambda row: row['prefix'])
        context_text = ('No common models are assumed. Each encoding pays for its own transmitted models and support.' if context == 'standalone' else
                        'Unique task source models in each exact prefix are transmitted once and identically charged to both encodings; preloaded does not mean free.')
        content += ('<section class="srb-context" data-srb-context="' + context + '"><h4>' + CONTEXT_NAMES[context] + '</h4><p>' + context_text + '</p>' +
                    total_table(rows, CONTEXT_NAMES[context] + ': complete logical UTF-8 bytes at each fixed held-out prefix.', CONTEXT_NAMES[context] + ' held-out cost comparison') +
                    cost_details(rows, context) + '</section>')
    content += ('<details class="srb-controls"><summary>Training validation, known-positive controls and stronger baselines</summary>'
                '<p>The eight words and codec were frozen before this evaluation. Training validation uses 128 tasks. The eight calibration tasks are separately selected known-positive controls, not held-out success evidence. Held out refers to this codec evaluation; the historical bank had already scanned the cohort.</p>')
    for field, title in [('training', 'Training validation'), ('calibration', 'Known-positive calibration')]:
        for context in CONTEXTS:
            rows = [row for row in results[field] if row['context'] == context]
            content += total_table(rows, title + ' · ' + CONTEXT_NAMES[context] + '.', title + ' ' + CONTEXT_NAMES[context] + ' costs')
    content += ('<p>If all target models are already available locally, their additional model payload is zero and operator reconstruction is unnecessary. No benefit over that stronger lookup baseline is inferred here. The complete replay ZIP is reproducibility material, not a codec compression ratio.</p></details>'
                '<p>Literal presentations, labels, offsets and original array lengths are recovered exactly. Restoration polynomials are charged DATA. Literal fallbacks remain available; the reported greedy encoding is not a global cost optimum.</p>'
                '<p><a href="sequence-reuse/proofs.html">Codec proofs, scope and replay commands</a> · '
                '<a download href="sequence-reuse/benchmark.json">Complete benchmark results (JSON)</a> · '
                '<a download href="' + escaped(archive['url']) + '">Download SRB-01</a> · '
                '<a href="sequence-reuse/archive.json">Archive hash</a></p></details>')
    return content
