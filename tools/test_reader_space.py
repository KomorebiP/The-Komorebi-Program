"""Hosted-byte accounting must count real files rather than remote manifests."""
import json
from pathlib import Path
import tempfile
import unittest
from reader_space import REPORT,measure,publish

class ReaderSpaceTests(unittest.TestCase):
    def test_real_files_partition_exactly_and_remote_sizes_do_not_count(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);(root/'assets').mkdir()
            (root/'build-info.json').write_text(json.dumps(dict(collection_revision='a'*40)))
            (root/'assets/example.bin').write_bytes(b'a'*1234)
            (root/'assets/runtime.json').write_text(json.dumps(dict(remote_files={'elsewhere':dict(size=10**12,url='https://example.invalid/runtime')})))
            expected=sum(p.stat().st_size for p in root.rglob('*') if p.is_file())
            report=publish(root)
            self.assertEqual(report['measured_bytes'],expected)
            self.assertEqual(sum(r['bytes'] for r in report['directories']),expected)
            self.assertEqual(sum(r['bytes'] for r in report['extensions']),expected)
            self.assertEqual(report['largest'][0]['path'],'assets/example.bin')
            self.assertEqual(measure(root),report)
            self.assertNotIn(REPORT,[r['path'] for r in report['largest']])

if __name__=='__main__':unittest.main()
