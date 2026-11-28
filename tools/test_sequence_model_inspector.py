import gzip,hashlib,json,pathlib,tempfile,unittest
from graph_formula_atlas import PreviewSite
from sequence_model_inspector import build_models,EDITION
ROOT=pathlib.Path(__file__).resolve().parents[1]
class ModelInspectorTests(unittest.TestCase):
    def test_every_delivered_model_preserves_exact_source_arrays_and_offset(self):
        source=ROOT/'research/sequence-federation-2026-11-28/inputs/rational-models.jsonl.gz'
        original={r['id']:r for r in map(json.loads,gzip.decompress(source.read_bytes()).splitlines())}
        with tempfile.TemporaryDirectory() as temp:
            site=PreviewSite(ROOT,pathlib.Path(temp));build_models(site)
            manifest=json.loads((site.output/'sequence-models/manifest.json').read_bytes());self.assertEqual(manifest['source_sha256'],hashlib.sha256(source.read_bytes()).hexdigest());seen=set()
            for entry in manifest['files']:
                raw=(site.output/entry['path']).read_bytes();self.assertEqual(hashlib.sha256(raw).hexdigest(),entry['sha256']);self.assertEqual(len(raw),entry['bytes'])
                for row in json.loads(raw):
                    rid=int(row['id'][1:]);self.assertNotIn(rid,seen);seen.add(rid);old=original[rid]
                    self.assertEqual(row['offset'],old['offset']);self.assertEqual(row['p'],list(map(str,old['p'])));self.assertEqual(row['q'],list(map(str,old['q'])));self.assertEqual(row['canonical_object_id'],old['canonical_object_id']);self.assertEqual(row['source_identity'],'CONDITIONAL');self.assertTrue(row['record_id'].startswith('SINS-01:'))
                    page=site.output/entry['path'].replace('data/','').replace('.json','.html');self.assertTrue(page.exists())
            self.assertEqual(seen,set(original));self.assertEqual(len(seen),41013)
            zero_page=(site.output/'sequence-models/00.html').read_text(encoding='utf-8').split('<details id="A000004">',1)[1].split('</details>',1)[0]
            self.assertIn('P is the zero polynomial',zero_page);self.assertNotIn('P degree 0',zero_page)
    def test_audited_core_and_public_packet_are_hash_bound(self):
        folder=ROOT/EDITION
        for row in json.loads((folder/'MANIFEST_SHA256.json').read_bytes())['files']:
            raw=(folder/row['path']).read_bytes();self.assertEqual(len(raw),row['size_bytes']);self.assertEqual(hashlib.sha256(raw).hexdigest(),row['sha256'])
        self.assertEqual((folder/'src/sequence-rational-core.mjs').read_bytes(),(ROOT/'website/assets/sequence-rational-core.mjs').read_bytes())
        audit=json.loads((folder/'results/audit.json').read_bytes());self.assertEqual(audit['ordered_test_cases'],1069);self.assertEqual(audit['outcomes'],dict(certified=778,excluded=288,unavailable=3));self.assertEqual(audit['new_oeis_labels'],0)
if __name__=='__main__':unittest.main()
