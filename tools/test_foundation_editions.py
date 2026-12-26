"""Fast inventory checks for the separate foundations reading editions."""
from hashlib import sha256
import json
from pathlib import Path
import unittest
from zipfile import ZipFile

from foundation_editions import INPUT, READER, SOURCES, COLLECTION
from reader_delivery import PAPER_DOWNLOADS


class FoundationsTest(unittest.TestCase):
    def test_dated_set(self):
        folder = Path(__file__).resolve().parents[1] / INPUT
        manifest = json.loads((folder / 'editions.json').read_bytes())
        rows = manifest['editions']
        self.assertEqual(len(rows), 16)
        self.assertEqual(len({row['work'] for row in rows}), 16)
        self.assertEqual(sum(row['pages'] for row in rows), 4550)
        self.assertEqual(sum(row['bookmarks'] for row in rows), 3903)
        self.assertTrue({READER, SOURCES, COLLECTION} <= PAPER_DOWNLOADS)
        with ZipFile(folder / 'papers-inputs.zip') as papers:
            for row in rows:
                file = row['file']
                raw = papers.read('papers/pdf/' + file) if row['id'] == 'I' else (folder / file).read_bytes()
                self.assertTrue(raw.startswith(b'%PDF-'))
                self.assertEqual(sha256(raw).hexdigest(), row['sha256'])
                self.assertEqual(row['original_sha256'] == row['sha256'], row['id'] == 'I')
                self.assertTrue(1 < row['atlas'] <= row['pages'])
        for path, digest in manifest['inputs_sha256'].items():
            self.assertEqual(sha256((folder / path).read_bytes()).hexdigest(), digest)
