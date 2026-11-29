import ast,hashlib,importlib.util,json,pathlib,shutil,subprocess,sys,tempfile,unittest,zipfile
from sequence_coverage_extension import load,build,EDITION,LEGACY,ARCHIVE
from graph_formula_atlas import PreviewSite
from check_reader_site import Page
ROOT=pathlib.Path(__file__).resolve().parents[1]
class QuadraticCoverageTests(unittest.TestCase):
    def test_metadata_loading_needs_only_standard_library(self):
        code="import pathlib,sys;sys.path.insert(0,'tools');from sequence_coverage_extension import load;assert load(pathlib.Path('.'))[1]['union_labels']==89624"
        subprocess.run([sys.executable,'-S','-B','-c',code],cwd=ROOT,check=True,capture_output=True,text=True)
    def test_disjoint_union_and_preserved_prior_records(self):
        folder,s,models,sources,prior,new,union=load(ROOT)
        self.assertEqual((len(prior),len(new),len(models),len(union)),(845,133,978,89624))
        self.assertFalse(prior&new);self.assertNotIn(17934,prior);self.assertIn(17934,new)
        old={r['id']:r for r in map(json.loads,(ROOT/LEGACY/'data/models.jsonl').read_text(encoding='utf-8').splitlines())}
        self.assertEqual({r['id']:r for r in models if r['id'] in prior},old)
        self.assertTrue(all(sources[i]['id']==i for i in prior|new))
    def test_generated_current_view_and_immutable_source_routes(self):
        folder,s,models,sources,prior,new,union=load(ROOT)
        with tempfile.TemporaryDirectory() as temp:
            site=PreviewSite(ROOT,pathlib.Path(temp));result=build(site)
            self.assertEqual((result['union_labels'],result['admission_records'],result['marginal_new_labels']),(89624,978,133))
            data=json.loads((site.output/'sequence-coverage/records.json').read_bytes());self.assertEqual(len(data),978);self.assertEqual(sum(r['cohort']=='new' for r in data),133)
            for r in data:self.assertEqual(r['terms'],list(map(str,sources[int(r['id'][1:])]['terms'])))
            for name in ('models.jsonl','sources.jsonl','union_covered_ids.json'):
                self.assertEqual((site.output/'sequence-coverage/sources'/name).read_bytes(),(ROOT/LEGACY/'data'/name).read_bytes())
            historical=json.loads((site.output/'sequence-coverage/summary.json').read_bytes());self.assertEqual(historical['union_labels'],89491);self.assertEqual(historical['archive']['sha256'],'a799e30db3044bd2c55278464814383a3ae2a1648a33c6adca18f723a3cb0e5d')
            self.assertEqual(result['archive']['sha256'],'ada1d84f0121e18b10557912c6b4689eacb40708316ae44ec70df9829b610d8f')
            with zipfile.ZipFile(site.output/ARCHIVE) as z:self.assertEqual(z.read('Komorebi_Quadratic_Source_Coverage_KCE03/data/models.jsonl'),(folder/'data/models.jsonl').read_bytes())
            for route in ('sequence-coverage.html','sequence-coverage/proofs.html'):
                text=(site.output/route).read_text(encoding='utf-8');p=Page(text);self.assertEqual(p.h1,1);self.assertEqual(p.main,1);self.assertEqual(len(p.ids),len(set(p.ids)))
    def test_frozen_new_input_mutation_rejected(self):
        with tempfile.TemporaryDirectory() as temp:
            root=pathlib.Path(temp)
            for edition in (LEGACY,EDITION):shutil.copytree(ROOT/edition,root/edition)
            target=root/EDITION/'data/sources.jsonl';target.write_bytes(target.read_bytes()+b' ')
            with self.assertRaisesRegex(ValueError,'Coverage edition changed'):load(root)
    def test_portable_exact_audit_and_independence_boundary(self):
        if importlib.util.find_spec('sympy') is None:self.skipTest('Exact audit requires pinned SymPy; Reader and focused sequence CI install it explicitly.')
        folder=ROOT/EDITION
        subprocess.run([sys.executable,'-B','-m','unittest','discover','-s','tests','-v'],cwd=folder,check=True,capture_output=True,text=True)
        tree=ast.parse((folder/'src/independent.py').read_text(encoding='utf-8'));imports=[n.module for n in ast.walk(tree) if isinstance(n,ast.ImportFrom)]+[a.name for n in ast.walk(tree) if isinstance(n,ast.Import) for a in n.names]
        self.assertFalse(set(imports)&{'quadratic','legacy_expressions'})
        with tempfile.TemporaryDirectory() as temp:
            output=pathlib.Path(temp)/'audit.json';subprocess.run([sys.executable,'-B',str(folder/'src/check_quadratic.py'),'--data',str(folder/'data'),'--out',str(output)],check=True,capture_output=True,text=True)
            result=json.loads(output.read_bytes());self.assertEqual(result['independent_source_positions'],7001);self.assertEqual(result['squared_inequality_checks'],9446)
            for key in ('offset','source_clause','ast','guards','source_context','term'):self.assertEqual(result[key+'_mutations_rejected'],133)
if __name__=='__main__':unittest.main()
