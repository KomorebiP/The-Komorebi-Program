import hashlib,json,pathlib,shutil,sys,tempfile,unittest
from sequence_overlap import build,section,EDITION,ARCHIVE
from graph_formula_atlas import PreviewSite
ROOT=pathlib.Path(__file__).resolve().parents[1]
class OverlapTests(unittest.TestCase):
 def test_exact_scope_increments_and_preserved_units(self):
  table=json.loads((ROOT/EDITION/'data/scope-overlaps.json').read_bytes());self.assertEqual(table['cohort'],41013);self.assertEqual(len(table['moduli']),16)
  r=next(r for r in table['moduli'] if r['modulus']==900);self.assertEqual((r['modular'],r['full_intersection'],r['tail_intersection'],r['outside_full'],r['outside_tail']),(984131333,984119173,984119173,12160,12160))
  self.assertEqual(r['outside_causal']-r['outside_full'],14881)
  for r in table['moduli']:
   for scope in ['causal','full','tail']:self.assertEqual(r[scope+'_typed_union'],table['rational'][scope]+r['modular']-r[scope+'_intersection'])
 def test_bound_archive_contains_portable_code_and_twelve_certificates(self):
  folder=ROOT/EDITION;manifest=json.loads((folder/'MANIFEST_SHA256.json').read_bytes())
  for row in manifest['files']:
   raw=(folder/row['path']).read_bytes();self.assertEqual(hashlib.sha256(raw).hexdigest(),row['sha256']);self.assertEqual(len(raw),row['size_bytes'])
  self.assertEqual(len(list((folder/'data/certificates').glob('*.json'))),12)
  for path in ['src/construct.py','src/check_operator.py','src/check_overlap.py','src/replay_packet.py','results/operator-review-v2.json']:self.assertTrue((folder/path).is_file())
 def test_static_routes_and_changed_packet_rejection(self):
  with tempfile.TemporaryDirectory() as temp:
   out=pathlib.Path(temp);site=PreviewSite(ROOT,out/'site');table,archive=build(site);body=section(site,table,archive)
   self.assertEqual(body.count('data-sov-modulus='),16);self.assertEqual(body.count('class="sov-example"'),12);self.assertIn('12,160',body);self.assertTrue((site.output/ARCHIVE).is_file())
   fake=out/'fake';shutil.copytree(ROOT/EDITION,fake/EDITION);(fake/EDITION/'unlisted.json').write_text('{}')
   with self.assertRaisesRegex(ValueError,'member set changed'):build(PreviewSite(fake,out/'bad'))
if __name__=='__main__':unittest.main()
