"""Portable replay, member-integrity and mutation controls. Standard library."""
import copy
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'src'))
import replay

class ReplayTests(unittest.TestCase):
    def test_manifest_file_set_hashes_and_rejected_traversal(self):
        with tempfile.TemporaryDirectory() as folder:
            root=Path(folder)
            self.assertFalse(replay.manifest_check(root)['present'])
            raw=b'exact bytes';(root/'input.bin').write_bytes(raw)
            manifest={'files':[{'path':'input.bin','size_bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}]}
            (root/'MANIFEST_SHA256.json').write_text(json.dumps(manifest))
            self.assertEqual(replay.manifest_check(root)['files_checked'],1)
            (root/'input.bin').write_bytes(b'mutated')
            with self.assertRaises(ValueError):replay.manifest_check(root)
            (root/'input.bin').write_bytes(raw);(root/'extra.bin').write_bytes(b'extra')
            with self.assertRaises(ValueError):replay.manifest_check(root)
            (root/'extra.bin').unlink()
            bad=copy.deepcopy(manifest);bad['files'].append(dict(bad['files'][0]))
            (root/'MANIFEST_SHA256.json').write_text(json.dumps(bad))
            with self.assertRaises(ValueError):replay.manifest_check(root)
            bad=copy.deepcopy(manifest);bad['files'][0]['path']='../input.bin'
            (root/'MANIFEST_SHA256.json').write_text(json.dumps(bad))
            with self.assertRaises(ValueError):replay.manifest_check(root)

    def test_all_certificates_and_fresh_recosted_mutations(self):
        result=replay.default_replay(ROOT)
        self.assertEqual(result['status'],'PASS')
        self.assertEqual(result['mode_counts'],{'causal':2,'full':4,'tail':11})
        self.assertEqual(result['certificates_checked'],17)
        self.assertEqual(result['exact_identity_assertion_events'],62)
        self.assertEqual(result['raw_boundary_assertion_events'],52)
        self.assertEqual(result['fresh_rejected_mutations'],{'offset':17,'word':2,'cutoff':1})
        self.assertFalse(result['node_executed'])
        self.assertNotIn('sympy',sys.modules)

    def test_unavailable_scope_status_and_request_mutations(self):
        data=replay.read_json(ROOT/'data/obstructions.json');selection=replay.read_json(ROOT/'data/pilot-pairs.json')
        self.assertEqual(replay.check_unavailable(data,selection)['records_checked'],7)
        for action in (lambda o:o.__setitem__('non_claim','All operators are impossible.'),lambda o:o.__setitem__('source_identity','EXACT'),lambda o:o['requests'][0]['result'].__setitem__('status','impossible'),lambda o:o['requests'][0].__setitem__('source',999999),lambda o:o['requests'].pop()):
            bad=copy.deepcopy(data);action(bad)
            with self.assertRaises(ValueError):replay.check_unavailable(bad,selection)

    def test_default_cli_from_unrelated_directory_has_no_machine_paths(self):
        with tempfile.TemporaryDirectory() as folder:
            result=subprocess.run([sys.executable,'-B',str(ROOT/'src/replay.py')],cwd=folder,capture_output=True,text=True,check=True)
        obj=json.loads(result.stdout)
        self.assertEqual(obj['status'],'PASS')
        self.assertFalse(obj['node_executed'])
        self.assertEqual(obj['new_oeis_labels'],0)
        self.assertEqual(obj['source_identity'],'CONDITIONAL')
        self.assertNotIn(str(ROOT.resolve()),result.stdout)
        self.assertNotIn(folder,result.stdout)

if __name__=='__main__':
    unittest.main()
