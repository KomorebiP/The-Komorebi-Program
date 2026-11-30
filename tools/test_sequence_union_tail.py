import hashlib,json,pathlib,shutil,tempfile,unittest
from sequence_union_tail import build,section,EDITION,ARCHIVE
from graph_formula_atlas import PreviewSite
ROOT=pathlib.Path(__file__).resolve().parents[1]
class UnionTailTests(unittest.TestCase):
 def test_aggregate_counts_keep_arithmetic_scope_and_units(self):
  c=json.loads((ROOT/EDITION/'data/global-counts.json').read_bytes());self.assertEqual(c['cohort'],41013);self.assertEqual(c['modular_union'],1438179518)
  self.assertEqual(c['typed_unions'],dict(causal=1438885091,full=1475409038,tail=1484507673));self.assertEqual(c['basis_primes'],[2,3,5,7]);self.assertEqual(len(c['moduli']),16)
  for r in c['per_modulus']:self.assertEqual(r['outside_union'],0);self.assertTrue(all(v==0 for v in r['projection_failures'].values()))
  self.assertEqual(c['source_identity'],'CONDITIONAL');self.assertIn('model-label',c['unit'])
 def test_packet_binds_all_tail_boundaries_and_disjoint_costs(self):
  root=ROOT/EDITION;manifest=json.loads((root/'MANIFEST_SHA256.json').read_bytes())
  for row in manifest['files']:
   raw=(root/row['path']).read_bytes();self.assertEqual(hashlib.sha256(raw).hexdigest(),row['sha256']);self.assertEqual(len(raw),row['size_bytes'])
  certs=[json.loads(p.read_bytes()) for p in (root/'data/certificates').glob('*.json')];self.assertEqual(len(certs),10)
  for c in certs:
   self.assertEqual(c['schema'],'SUT01-tail-operator-v1');self.assertGreater(c['boundary']['lane_cutoff'],0);self.assertEqual(c['boundary']['safe_local_cutoff'],4*c['boundary']['lane_cutoff'])
   costs=c['description_bytes'];self.assertEqual(sum(costs[k] for k in ['source','target','operator','boundary','other_payload']),costs['full_payload'])
 def test_static_routes_archives_and_unlisted_member_rejection(self):
  with tempfile.TemporaryDirectory() as temp:
   out=pathlib.Path(temp);site=PreviewSite(ROOT,out/'site');counts,archive=build(site);body=section(site,counts,archive)
   self.assertIn('1,438,179,518',body);self.assertIn('1,475,409,038',body);self.assertIn('1,484,507,673',body);self.assertEqual(body.count('class="sut-example"'),10)
   self.assertIn('at least one',body);self.assertIn('The browser checks membership',body);self.assertIn('Compact UTF-8 JSON bytes',body);self.assertTrue((site.output/ARCHIVE).is_file())
   fake=out/'fake';shutil.copytree(ROOT/EDITION,fake/EDITION);(fake/EDITION/'unlisted.txt').write_text('changed')
   with self.assertRaisesRegex(ValueError,'member set changed'):build(PreviewSite(fake,out/'bad'))
if __name__=='__main__':unittest.main()
