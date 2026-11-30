import copy,hashlib,json,pathlib,shutil,tempfile,unittest,zipfile
from sequence_reuse_benchmark import build,panel,validate_results,checked_packet,EDITION,ARCHIVE,BENCHMARK
from graph_formula_atlas import PreviewSite
ROOT=pathlib.Path(__file__).resolve().parents[1]
class ReuseBenchmarkTests(unittest.TestCase):
 def result(self):return json.loads((ROOT/EDITION/BENCHMARK).read_bytes())
 def test_measured_scope_and_cost_mutations(self):
  data=self.result();validate_results(data);self.assertEqual(len(data['prefixes']),12)
  for row in data['prefixes']:self.assertEqual(row['savings_bytes'],-22524);self.assertEqual(row['encoded_targets'],0)
  self.assertEqual(data['summary']['heldout_outcomes'],dict(tasks=512,matched=0,no_match=512,unavailable=0))
  for field in ['savings_bytes','matched_tasks']:
   altered=copy.deepcopy(data);altered['prefixes'][0][field]=999999
   with self.assertRaises(ValueError):validate_results(altered)
  altered=copy.deepcopy(data);altered['prefixes'][0]['bank']['support_bytes']-=1
  with self.assertRaisesRegex(ValueError,'logical cost'):validate_results(altered)
 def test_deterministic_archive_and_exact_download_bytes(self):
  with tempfile.TemporaryDirectory() as folder:
   root=pathlib.Path(folder);one=PreviewSite(ROOT,root/'one');two=PreviewSite(ROOT,root/'two');data,a=build(one);_,b=build(two)
   self.assertEqual(a,b);self.assertEqual((one.output/ARCHIVE).read_bytes(),(two.output/ARCHIVE).read_bytes());self.assertEqual((one.output/'sequence-reuse/benchmark.json').read_bytes(),(ROOT/EDITION/BENCHMARK).read_bytes())
   with zipfile.ZipFile(one.output/ARCHIVE) as bundle:
    self.assertEqual(len(bundle.namelist()),len(set(bundle.namelist())))
    self.assertEqual(bundle.read('Komorebi_Sequence_Reuse_Benchmark_SRB01/src/check_reuse.py'),(ROOT/EDITION/'src/check_reuse.py').read_bytes())
   self.assertIn(ARCHIVE,__import__('reader_delivery').SOURCE_ZIPS)
 def test_changed_or_unlisted_packet_members_rejected(self):
  with tempfile.TemporaryDirectory() as folder:
   root=pathlib.Path(folder);shutil.copytree(ROOT/EDITION,root/'packet');packet=root/'packet';p=packet/'README.md';p.write_bytes(p.read_bytes()+b'changed')
   with self.assertRaisesRegex(ValueError,'packet changed'):checked_packet(packet)
   (packet/'rogue').write_bytes(b'new')
   with self.assertRaisesRegex(ValueError,'member set'):checked_packet(packet)
 def test_static_collapsed_report_preserves_negative_result_and_no_bank_buttons(self):
  data=self.result();html=panel(PreviewSite(ROOT,ROOT/'previews/unused'),data,dict(url=ARCHIVE))
  self.assertIn('<details id="srb01-benchmark"',html);self.assertNotIn('id="srb01-benchmark" open',html)
  self.assertIn('-22,524',html);self.assertIn('Negative savings mean the bank encoding costs more',html);self.assertIn('preloaded does not mean free',html);self.assertIn('CONDITIONAL',html)
  self.assertNotIn('<button',html);self.assertNotIn('<form',html);self.assertIn('tabindex="0"',html)
if __name__=='__main__':unittest.main()
