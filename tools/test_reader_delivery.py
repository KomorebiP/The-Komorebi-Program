"""Check source, export, native-link and index preservation across packaging."""
import gzip
import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from http.client import RemoteDisconnected
from urllib.error import HTTPError
from unittest.mock import patch

from reader_delivery import asset_name, package, prove_page_contents, rewrite_links, verify
from publish_reader_downloads import confirm_asset, publish, upload_asset


class DeliveryTests(unittest.TestCase):
    def fixture(self, base):
        root, assets = base/'site', base/'exports'
        root.mkdir()
        source = b'unchanged manuscript and PDF bytes'
        data = json.dumps({'version': 1, 'exact': r'\\Phi  x', 'unicode': '\u03b1', 'rows': ['context '*100]*50}).encode()
        files = {'build-info.json': json.dumps({'collection_revision': 'a'*40}).encode(),
                 'assets/reader-data.js': b'/* loader */', 'assets/vendor/fflate-0.8.3.js': b'/* pinned */',
                 'documents/files/original/source.json': data, 'documents/files/original/book.pdf': source,
                 'notation/data/book.json': data, 'notation/reader/book.json': data,
                 'notation/search.json': data, 'search-index.json': data, 'side-reader-index.json': data,
                 'sequence-models/data/00.json': data, 'sequence-models/discovery.json': data,
                 'assets/sequence-library-data.json': data, 'assets/sequence-generalized-data.json': data,
                 'assets/sequence-formulas.json': data, 'assets/sequence-contextual-formulas.json': data, 'assets/sequence-formula-source.zip': b'exact sequence source archive',
                 'downloads/komorebi-sequence-inspector-sins01.zip': b'exact model audit archive',
                 'downloads/komorebi-quadratic-source-coverage-kce03.zip': b'exact quadratic audit archive',
                 'downloads/komorebi-source-parser-audit-kpa01.zip': b'exact independent parser audit archive',
                 'assets/weighted-central-binomial-hankel.pdf': b'exact current paper PDF',
                 'assets/weighted-central-binomial-hankel.html': b'<!doctype html><html><head><title>Paper</title></head><body>Exact paper</body></html>',
                 'sequence-workspace/lane-index.json': data, 'sequence-workspace/modular-membership-index.json': data,
                 'downloads/komorebi-sequence-workspace-uws01.zip': b'exact workspace archive',
                 'downloads/book.zip': b'byte-identical archive',
                 'downloads/komorebi-lean-runner.zip': b'complete native runner bytes',
                 'lean/browser/catalog.json': data,
                 'lean/browser/sources.zip': b'small same-origin browser payload'}
        bundle = dict(work='book', url='downloads/book.zip', archive_bytes=len(files['downloads/book.zip']),
                      archive_sha256=hashlib.sha256(files['downloads/book.zip']).hexdigest(), files=[{'path': 'book.pdf'}])
        files['downloads/index.json'] = json.dumps([bundle]).encode()
        search = 'search/'+'a'*40+'/'
        for path in ('metadata.json', 'terms.json', 'postings/0.json', 'entries/0.json'):
            files[search+path] = data
        for stage in range(15, 19):
            files[f'assets/chemistry/stage{stage}-replay.zip'] = b'exact chemistry replay'
        page = ('<!doctype html><html><head><title>Reader</title></head><body><main><h1>Book</h1>'
                '<a href="../downloads/book.zip">Download</a><a href=data/book.json download>JSON</a>'
                '<a href="../assets/weighted-central-binomial-hankel.pdf">Paper PDF</a>'
                '<a href="../assets/weighted-central-binomial-hankel.html">Offline HTML</a>'
                '<a href="../assets/chemistry/stage18-replay.zip" download>Exact replay</a>'
                '<a href="../downloads/komorebi-lean-runner.zip" download>Native Lean runner</a>'
                '<form data-source="data/book.json"></form><p>Exact \\Phi and \u03b1</p></main></body></html>')
        files['notation/book.html'] = page.encode()
        files['404.html'] = b'<html><head><title>Missing page</title></head><body><main>Find a page</main></body></html>'
        for path, raw in files.items():
            target = root/path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(raw)
        return root, assets, files

    def test_packaging_preserves_sources_and_exports_and_reduces_storage(self):
        with tempfile.TemporaryDirectory() as directory:
            root, assets, original = self.fixture(Path(directory))
            report = package(root, assets)
            manifest = verify(root, assets)
            self.assertTrue(report['byte_identity_verified'])
            self.assertIn('sequence-models/data/00.json',manifest['files'])
            self.assertIn('assets/sequence-formula-source.zip',manifest['files'])
            self.assertEqual(manifest['files']['lean/browser/catalog.json']['gzip'],'lean/browser/catalog.json.gz')
            self.assertEqual((root/'lean/browser/sources.zip').read_bytes(),original['lean/browser/sources.zip'])
            self.assertEqual((assets/'komorebi-lean-runner.zip').read_bytes(),original['downloads/komorebi-lean-runner.zip'])
            search = 'search/'+'a'*40+'/'
            for path in ('metadata.json', 'terms.json', 'postings/0.json'):
                self.assertEqual(manifest['files'][search+path]['gzip'], search+path+'.gz')
            self.assertEqual((root/(search+'entries/0.json')).read_bytes(), original[search+'entries/0.json'])
            for name in ('pdf', 'html'):
                self.assertIn('assets/weighted-central-binomial-hankel.'+name, manifest['files'])
            for path in ('documents/files/original/source.json', 'documents/files/original/book.pdf'):
                self.assertEqual((root/path).read_bytes(), original[path])
            for path, record in manifest['files'].items():
                self.assertFalse((root/path).exists())
                self.assertEqual((assets/record['asset']).read_bytes(), original[path])
                if 'gzip' in record:
                    self.assertEqual(gzip.decompress((root/record['gzip']).read_bytes()), original[path])
            page = (root/'notation/book.html').read_text(encoding='utf-8')
            self.assertIn('data-source="data/book.json"', page)
            self.assertIn('>Download</a>', page)
            self.assertIn('>JSON</a>', page)
            self.assertIn('data-reader-delivery', page)
            self.assertIn('releases/download/reader-downloads-'+'a'*40+'/book.zip', page)
            self.assertIn('notation--data--book.json', page)
            self.assertIn('assets--weighted-central-binomial-hankel.pdf', page)
            self.assertIn('assets--weighted-central-binomial-hankel.html', page)
            for stage in range(15, 19):
                path = f'assets/chemistry/stage{stage}-replay.zip'
                self.assertEqual(manifest['files'][path]['asset'], f'stage{stage}-replay.zip')
            self.assertIn(manifest['files']['assets/chemistry/stage18-replay.zip']['export_url'], page)
            self.assertIn('retained-downloads', (root/'404.html').read_text())
            self.assertIn(manifest['files']['downloads/komorebi-lean-runner.zip']['export_url'],page)
            bundle = json.loads((root/'downloads/index.json').read_bytes())[0]
            self.assertEqual(bundle['local_url'], 'downloads/book.zip')
            self.assertEqual(bundle['files'], [{'path': 'book.pdf'}])

    def test_links_are_rewritten_only_for_known_local_exports(self):
        record = {'export_url': 'https://github.com/example/release/data.json'}
        records = {'notation/data/book.json': record}
        text = '<a href="data/book.json?v=1">Export</a><a href="https://other.test/notation/data/book.json">Other</a><form data-source="data/book.json"></form>'
        result = rewrite_links(text, 'notation/book.html', records)
        self.assertIn('href="'+record['export_url']+'"', result)
        self.assertIn('https://other.test/notation/data/book.json', result)
        self.assertIn('data-source="data/book.json"', result)
        prove_page_contents(text, result, 'notation/book.html', records)
        with self.assertRaisesRegex(ValueError, 'changed page contents'):
            prove_page_contents(text, result.replace('>Other<', '>Changed<'), 'notation/book.html', records)

    def test_corrupted_compressed_index_is_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            root, assets, _ = self.fixture(Path(directory))
            package(root, assets)
            (root/'notation/data/book.json.gz').write_bytes(gzip.compress(b'wrong'))
            with self.assertRaisesRegex(ValueError, 'Index identity'):
                verify(root, assets)

    def test_unsafe_or_ambiguous_asset_names_are_rejected(self):
        for path in ('../source.json', 'bad--name.json', 'bad?name.json'):
            with self.assertRaises(ValueError): asset_name(path)

    def test_publication_is_bound_to_workflow_revision(self):
        with tempfile.TemporaryDirectory() as directory:
            root, assets, _ = self.fixture(Path(directory))
            package(root, assets)
            with patch.dict('os.environ', {'GITHUB_REPOSITORY': 'other/repo', 'GITHUB_SHA': 'a'*40}):
                with self.assertRaisesRegex(ValueError, 'workflow revision'):
                    publish(root, assets, 'not-a-secret')

    def test_disconnected_upload_is_reconciled_against_the_remote_digest(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)/'same.zip'
            raw = b'original exact asset bytes'
            path.write_bytes(raw)
            asset = dict(name='same.zip', state='uploaded', size=len(raw),
                         digest='sha256:'+hashlib.sha256(raw).hexdigest())
            with patch('publish_reader_downloads.request',
                       side_effect=[RemoteDisconnected('upload finished but response lost'), [asset]]) as request:
                actual = upload_asset('https://api.github.com/repos/example/repo',
                                      1234, path.name, path, 'token')
            self.assertEqual(actual, asset)
            self.assertEqual(request.call_count, 2, 'A matching uploaded asset must not be sent again.')
            self.assertEqual(request.call_args_list[0].kwargs['timeout'], 300)
            self.assertNotIn('data', request.call_args_list[1].kwargs)

    def test_missing_transient_upload_retries_and_reconfirms_exact_digest(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)/'same.zip'
            raw = b'unchanged bytes'
            path.write_bytes(raw)
            asset = dict(name='same.zip', state='uploaded', size=len(raw),
                         digest='sha256:'+hashlib.sha256(raw).hexdigest())
            failure = HTTPError('https://uploads.github.com/',503,'transient outage',{},None)
            with patch('publish_reader_downloads.request',
                       side_effect=[failure, [], asset]) as request, \
                 patch('publish_reader_downloads.sleep') as sleep:
                actual = upload_asset('https://api.github.com/repos/example/repo',
                                      1234, path.name, path, 'token')
            self.assertEqual(actual, asset)
            self.assertEqual(request.call_count, 3)
            sleep.assert_called_once_with(5)

    def test_ambiguous_duplicate_upload_is_accepted_only_after_digest_check(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)/'same.zip'
            raw = b'original bytes'
            path.write_bytes(raw)
            asset = dict(name='same.zip', state='uploaded', size=len(raw),
                         digest='sha256:'+hashlib.sha256(raw).hexdigest())
            duplicate = HTTPError('https://uploads.github.com/',422,'already exists',{},None)
            with patch('publish_reader_downloads.request',
                       side_effect=[duplicate, [asset]]) as request:
                result = upload_asset('https://api.github.com/repos/example/repo',
                                      1234, path.name, path, 'token')
            self.assertEqual(result, asset)
            self.assertEqual(request.call_count, 2)

    def test_release_upload_never_replaces_an_asset_with_a_different_digest(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)/'same.zip'
            path.write_bytes(b'unmodified')
            existing = dict(name='same.zip', size=len(b'unmodified'),
                            state='uploaded', digest='sha256:'+'0'*64)
            with patch('publish_reader_downloads.request',
                       side_effect=[RemoteDisconnected('connection closed'), [existing]]) as request:
                with self.assertRaisesRegex(ValueError, 'different digest'):
                    upload_asset('https://api.github.com/repos/example/repo',
                                 1234, path.name, path, 'token')
            self.assertEqual(request.call_count, 2)

    def test_exhausted_upload_does_not_fake_publication(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)/'same.zip'
            path.write_bytes(b'unmodified')
            with patch('publish_reader_downloads.request',
                       side_effect=[RemoteDisconnected('closed'), [],
                                    RemoteDisconnected('closed again'), []]) as request, \
                 patch('publish_reader_downloads.sleep') as sleep:
                with self.assertRaisesRegex(RuntimeError, 'could not be confirmed'):
                    upload_asset('https://api.github.com/repos/example/repo',
                                 1234, path.name, path, 'token', max_attempts=2)
            self.assertEqual(request.call_count, 4)
            sleep.assert_called_once_with(5)

    def test_permanent_upload_failure_is_not_retried(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)/'same.zip'
            path.write_bytes(b'unmodified')
            denied = HTTPError('https://uploads.github.com/',403,'not authorized',{},None)
            with patch('publish_reader_downloads.request', side_effect=denied) as request:
                with self.assertRaises(HTTPError):
                    upload_asset('https://api.github.com/repos/example/repo',
                                 1234, path.name, path, 'token')
            request.assert_called_once()

    def test_existing_release_assets_must_match(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)/'file.json'
            path.write_bytes(b'unchanged')
            value = dict(size=9, digest='sha256:'+hashlib.sha256(b'unchanged').hexdigest())
            confirm_asset(value, path)
            with self.assertRaisesRegex(ValueError, 'different digest'):
                confirm_asset({**value, 'digest': 'sha256:'+'0'*64}, path)


if __name__ == '__main__':
    unittest.main()
