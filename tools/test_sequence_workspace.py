"""Preserved populations, source pins and public packet rejection checks."""
import hashlib,json,pathlib,shutil,tempfile,unittest
from sequence_workspace_data import load,build_research,EDITION
from graph_formula_atlas import PreviewSite
ROOT=pathlib.Path(__file__).resolve().parents[1]
class WorkspaceTests(unittest.TestCase):
 def test_cohort_and_names_are_separate_pinned_metadata(self):
  _,pins,names,lane,mod=load(ROOT)
  self.assertEqual(len(names),41013);self.assertIn('Fibonacci',names[45]);self.assertEqual([r[0] for r in lane['labels']],mod['ids'])
  self.assertEqual(lane['counts']['full_union_pairs'],1419567794);self.assertEqual(lane['counts']['tail_union_pairs'],1432502749)
  self.assertEqual(mod['moduli']['900']['pairs'],984131333);self.assertEqual(mod['moduli']['900']['outside_rational_causal'],27041)
  self.assertEqual(pins['new_oeis_labels'],0);self.assertEqual(pins['metadata_source']['source_identity'],'CONDITIONAL')
 def test_mutated_classification_and_unlisted_packet_members_are_rejected(self):
  with tempfile.TemporaryDirectory() as temp:
   root=pathlib.Path(temp);folder=root/EDITION;shutil.copytree(ROOT/EDITION,folder)
   model='research/sequence-federation-2026-11-28/inputs/rational-models.jsonl.gz';(root/model).parent.mkdir(parents=True);shutil.copyfile(ROOT/model,root/model)
   target=folder/'data/lane-index.json';raw=target.read_bytes();target.write_bytes(raw+b' ')
   with self.assertRaisesRegex(ValueError,'Workspace index changed'):load(root)
   target.write_bytes(raw);(folder/'unlisted.json').write_text('{}')
   with self.assertRaisesRegex(ValueError,'member set changed'):build_research(PreviewSite(root,root/'site'),folder)
 def test_downloadable_code_and_bounded_evidence_are_hash_bound(self):
  folder=ROOT/EDITION;manifest=json.loads((folder/'MANIFEST_SHA256.json').read_bytes())
  for row in manifest['files']:
   raw=(folder/row['path']).read_bytes();self.assertEqual(hashlib.sha256(raw).hexdigest(),row['sha256']);self.assertEqual(len(raw),row['size_bytes'])
  for name in ['sequence-workspace-core.mjs','sequence-four-lane-core.mjs','sequence-modular-transfer-core.mjs','sequence-connection-worker.mjs','sequence-workspace-ui.mjs']:
   self.assertEqual((folder/'website/assets'/name).read_bytes(),(ROOT/'website/assets'/name).read_bytes())
  review=json.loads((folder/'results/proof-review.json').read_bytes());self.assertEqual(review['primary_verdict'],'conditional on a named input')
if __name__=='__main__':unittest.main()
