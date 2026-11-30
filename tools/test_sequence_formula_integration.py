"""Sealed ZIP identity is independent of host path ordering. Komorebi P."""
import hashlib,json,shutil,tempfile,unittest,zipfile
from pathlib import Path
from sequence_formula_integration import build,EDITION,ARCHIVE
from graph_formula_atlas import PreviewSite
ROOT=Path(__file__).resolve().parents[1]
class FormulaIntegrationDelivery(unittest.TestCase):
 def test_casefold_order_reproduces_the_sealed_archive(self):
  with tempfile.TemporaryDirectory() as temp:
   site=PreviewSite(ROOT,Path(temp));build(site);raw=(site.output/ARCHIVE).read_bytes()
   self.assertEqual(hashlib.sha256(raw).hexdigest(),'a8eeed870ed0de9846d6421795f6afeba83f6ba43352d2618322069dfff6f902')
   with zipfile.ZipFile(site.output/ARCHIVE) as z:
    self.assertEqual(z.namelist(),sorted(z.namelist(),key=str.casefold));self.assertIsNone(z.testzip())
    self.assertEqual(len(z.namelist()),37)
 def test_source_mutation_and_extra_members_are_rejected(self):
  with tempfile.TemporaryDirectory() as temp:
   root=Path(temp);shutil.copytree(ROOT/EDITION,root/EDITION);site=PreviewSite(root,root/'site')
   target=root/EDITION/'README.md';raw=target.read_bytes();target.write_bytes(raw+b' changed')
   with self.assertRaisesRegex(ValueError,'source changed'):build(site)
   target.write_bytes(raw);(root/EDITION/'extra.txt').write_text('unlisted')
   with self.assertRaisesRegex(ValueError,'member set changed'):build(site)
if __name__=='__main__':unittest.main()
