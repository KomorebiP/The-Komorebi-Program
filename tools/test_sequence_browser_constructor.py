import hashlib,json,pathlib,shutil,tempfile,unittest
from sequence_browser_constructor import build,panel,EDITION,ARCHIVE,MODULES
from graph_formula_atlas import PreviewSite
ROOT=pathlib.Path(__file__).resolve().parents[1]
class BrowserConstructorTests(unittest.TestCase):
 def test_sealed_selected_requests_and_cost_partitions(self):
  folder=ROOT/EDITION;m=json.loads((folder/'MANIFEST_SHA256.json').read_bytes())
  for row in m['files']:
   raw=(folder/row['path']).read_bytes();self.assertEqual(hashlib.sha256(raw).hexdigest(),row['sha256']);self.assertEqual(len(raw),row['size_bytes'])
  certs=[json.loads(p.read_bytes()) for p in (folder/'data/certificates').glob('*.json')];self.assertEqual(len(certs),17)
  self.assertEqual({mode:sum(c['mode']==mode for c in certs) for mode in ['causal','full','tail']},dict(causal=2,full=4,tail=11))
  for c in certs:
   self.assertEqual(c['source_identity'],'CONDITIONAL');cost=c['description_bytes'];self.assertEqual(sum(cost[k] for k in ['source','target','operator','boundary','other_payload']),cost['full_payload'])
   if c['mode']=='full':self.assertEqual(c['residuals'],[['0']]*4);self.assertEqual(c['boundary']['lane_cutoff'],0)
 def test_static_fallback_exports_and_bounds(self):
  with tempfile.TemporaryDirectory() as temp:
   site=PreviewSite(ROOT,pathlib.Path(temp));meta=build(site);body=panel(site)
   self.assertEqual(meta['new_oeis_labels'],0);self.assertEqual(meta['modes'],['causal','full','tail']);self.assertTrue((site.output/ARCHIVE).is_file())
   self.assertIn('id="sbc01-form" hidden',body);self.assertIn('id="sbc01-cancel" disabled',body);self.assertIn('CONDITIONAL',body);self.assertIn('not a general impossibility',body)
   self.assertIn('17 independently checked examples',(site.output/'sequence-constructor/proofs.html').read_text(encoding='utf-8'))
   self.assertEqual(len(list((site.output/'sequence-constructor/certificates').glob('*.json'))),17)
 def test_independent_worker_and_immutable_source_snapshots(self):
  packet=ROOT/EDITION
  for name in MODULES:self.assertEqual((ROOT/'website/assets'/name).read_bytes(),(packet/'website/assets'/name).read_bytes())
  checker=(ROOT/'website/assets/sequence-constructor-checker.mjs').read_text();self.assertNotIn('import ',checker)
  worker=(ROOT/'website/assets/sequence-constructor-worker.mjs').read_text();self.assertIn('verifyBrowserOperator',worker);self.assertIn('constructBrowserOperator',worker)
  self.assertIn(ARCHIVE,__import__('reader_delivery').SOURCE_ZIPS)
 def test_tampered_or_unlisted_member_rejected(self):
  with tempfile.TemporaryDirectory() as temp:
   root=pathlib.Path(temp);shutil.copytree(ROOT/EDITION,root/EDITION)
   path=root/EDITION/'README.md';path.write_bytes(path.read_bytes()+b'changed')
   with self.assertRaisesRegex(ValueError,'packet changed'):build(PreviewSite(root,root/'out'))
   path=root/EDITION/'unlisted';path.write_bytes(b'changed')
   with self.assertRaisesRegex(ValueError,'member set changed'):build(PreviewSite(root,root/'out'))
if __name__=='__main__':unittest.main()
