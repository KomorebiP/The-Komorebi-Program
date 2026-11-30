import hashlib,json,sys,tempfile,unittest
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from replay import check_packet
class SealTests(unittest.TestCase):
 def fixture(self,root):
  raw=b'checked source\n';(root/'proof.md').write_bytes(raw)
  row=dict(path='proof.md',size_bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest());(root/'MANIFEST_SHA256.json').write_text(json.dumps(dict(files=[row])))
  return row
 def test_valid_seal_and_changed_source_are_distinguished(self):
  with tempfile.TemporaryDirectory() as folder:
   root=Path(folder);self.fixture(root);self.assertEqual(check_packet(root)['status'],'PASS');(root/'proof.md').write_bytes(b'forged source\n')
   with self.assertRaisesRegex(ValueError,'hash changed'):check_packet(root)
 def test_member_injection_duplicate_and_traversal_rejected(self):
  with tempfile.TemporaryDirectory() as folder:
   root=Path(folder);row=self.fixture(root);(root/'rogue').write_bytes(b'new')
   with self.assertRaisesRegex(ValueError,'member set'):check_packet(root)
   (root/'MANIFEST_SHA256.json').write_text(json.dumps(dict(files=[row,row])))
   with self.assertRaisesRegex(ValueError,'unsafe/duplicate'):check_packet(root)
   (root/'MANIFEST_SHA256.json').write_text(json.dumps(dict(files=[dict(row,path='../proof.md')])))
   with self.assertRaisesRegex(ValueError,'unsafe/duplicate'):check_packet(root)
if __name__=='__main__':unittest.main()
