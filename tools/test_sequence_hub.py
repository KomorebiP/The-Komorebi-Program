import json,pathlib,shutil,tempfile,unittest,subprocess,sys
from sequence_hub import load,build,navigation,add_navigation,EDITION,overview,census,tools_and_sources
from graph_formula_atlas import PreviewSite
from check_reader_site import Page
ROOT=pathlib.Path(__file__).resolve().parents[1]
class SequenceHubTests(unittest.TestCase):
    def test_navigation_import_needs_only_standard_library(self):
        code="import sys; sys.path.insert(0,'tools'); from sequence_hub import navigation,render_source; assert 'transfer-census' in navigation('sequence-library.html'); assert '<h2>' in render_source('# Source title')"
        subprocess.run([sys.executable,'-S','-B','-c',code],cwd=ROOT,check=True,capture_output=True,text=True)
    def test_scoped_counts_and_generated_structure(self):
        folder,d=load(ROOT)
        self.assertEqual(d['full_transfer_union'],1419567794)
        r=next(r for r in d['modular'] if r['modulus']==900)
        self.assertEqual(r['pairs'],984131333);self.assertEqual(r['outside_rational_causal'],27041)
        self.assertFalse(d['new_formula_total_established'])
        with tempfile.TemporaryDirectory() as tmp:
            s=PreviewSite(ROOT,pathlib.Path(tmp));result=build(s)
            self.assertEqual(result['archive']['sha256'],'35360a3d59fa72d9712c2ccb1857eee0973383fd768655161140b6162aeb8a0c')
            page=Page((s.output/'sequence-federation/proofs.html').read_text(encoding='utf-8'))
            self.assertEqual(page.h1,1);self.assertEqual(page.main,1);self.assertEqual(len(page.ids),len(set(page.ids)))
            text='<h1>Library</h1>'+overview(ROOT,2333,5000)+census(ROOT)+tools_and_sources()
            page=Page(text);self.assertEqual(page.h1,1);self.assertEqual(len(page.ids),len(set(page.ids)))
            self.assertTrue(all(c.get('id') in page.labels or c.get('aria-label') for c in page.inputs))
    def test_navigation_preserves_original_article_bytes(self):
        class Site:
            rel=staticmethod(lambda target,page:'../'+target)
        source='<article id="manuscript"><h1>Frozen source</h1><p>x^2 + 1</p></article>'
        body=add_navigation(Site(),'sequence-hankel-final.html',source)
        self.assertIn(source,body);self.assertLess(body.index('data-sequence-hub-nav'),body.index('<article'))
        self.assertEqual(add_navigation(Site(),'sequence-hankel-final.html',body).count('data-sequence-hub-nav'),1)
        self.assertIn('../sequence-library.html#transfer-census',navigation('sequences/A000045.html'))
    def test_mutated_inventory_input_is_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=pathlib.Path(tmp);shutil.copytree(ROOT/EDITION,root/EDITION)
            p=root/EDITION/'inputs/rational-lanes4.json';p.write_bytes(p.read_bytes()+b' ')
            with self.assertRaisesRegex(ValueError,'Sequence federation source changed'):load(root)
if __name__=='__main__':unittest.main()
