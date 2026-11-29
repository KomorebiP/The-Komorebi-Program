import copy,importlib.util,json,pathlib,shutil,subprocess,sys,tempfile,unittest,zipfile
from sequence_source_parser_audit import check,build,EDITION,ARCHIVE,PAGE
from graph_formula_atlas import PreviewSite
from check_reader_site import Page
ROOT=pathlib.Path(__file__).resolve().parents[1]
KCE='research/sequence-quadratic-coverage-2026-11-29'
def models():return [json.loads(line) for line in (ROOT/KCE/'data/models.jsonl').read_bytes().splitlines()]

class SourceParserAuditTests(unittest.TestCase):
    def test_all_133_literal_sources_pass_required_gate(self):
        folder,status=check(ROOT,models())
        self.assertEqual(status['source_records'],133);self.assertEqual(status['differential_cases'],1428)
        self.assertEqual(status['database']['sequence_rows'],133);self.assertEqual(status['database']['formula_rows'],187)
        self.assertEqual(status['new_oeis_labels'],0);self.assertEqual(status['coverage_union'],89624)

    def test_changed_model_tree_and_legacy_sentinel_are_rejected(self):
        rows=models();rows[0]['source_ast']=['add',rows[0]['source_ast'],['const',1,1]]
        with self.assertRaisesRegex(ValueError,'Independent source audit mismatch'):check(ROOT,rows)
        rows=models();rows[0]['source_clause']['body']='a(n)=floor(sqrt(n)) END + 1'
        with self.assertRaisesRegex(ValueError,'Independent source parser rejected'):check(ROOT,rows)

    def test_frozen_parser_mutation_fails_before_loading(self):
        with tempfile.TemporaryDirectory() as temp:
            root=pathlib.Path(temp);shutil.copytree(ROOT/EDITION,root/EDITION)
            path=root/EDITION/'src/source_parser.py';path.write_bytes(path.read_bytes()+b'\n# changed\n')
            with self.assertRaisesRegex(ValueError,'Parser audit edition changed'):check(root,models())

    def test_current_audit_page_and_archive_preserve_sealed_bytes(self):
        with tempfile.TemporaryDirectory() as temp:
            site=PreviewSite(ROOT,pathlib.Path(temp));report=build(site,models())
            self.assertEqual(report['archive']['sha256'],'d26a7c659b8352e441eba43992e2d828072ad5df0667ac2215ff057833302428')
            self.assertEqual(report['archive']['bytes'],249637)
            text=(site.output/PAGE).read_text(encoding='utf-8');page=Page(text)
            self.assertEqual(page.h1,1);self.assertEqual(page.main,1);self.assertEqual(len(page.ids),len(set(page.ids)))
            self.assertIn('KPA01-L01',text);self.assertIn('CONDITIONAL',text);self.assertIn('END + 1',text)
            with zipfile.ZipFile(site.output/ARCHIVE) as archive:
                self.assertEqual(len(archive.namelist()),34)
                self.assertEqual(archive.read('Komorebi_Source_Parser_Audit_KPA01/src/source_parser.py'),(ROOT/EDITION/'src/source_parser.py').read_bytes())

    def test_portable_audit_reproduces_source_and_failure_controls(self):
        if importlib.util.find_spec('sympy') is None:self.skipTest('Portable arithmetic replay requires the already pinned SymPy dependency.')
        folder=ROOT/EDITION
        subprocess.run([sys.executable,'-B','src/verify_package.py'],cwd=folder,check=True,capture_output=True,text=True)
        with tempfile.TemporaryDirectory() as temp:
            subprocess.run([sys.executable,'-B',str(folder/'src/audit.py'),'--out',temp],check=True,capture_output=True,text=True,timeout=45)
            result=json.loads((pathlib.Path(temp)/'audit.json').read_bytes())
            self.assertEqual(result['independent_source_positions'],7001);self.assertEqual(result['squared_inequality_checks'],9446)
            self.assertEqual(result['differential_cases'],1428);self.assertEqual(result['historical_malformed_controls'],3)
            self.assertEqual(result['database']['sequence_rows'],0);self.assertIn('not rerun',result['database']['status'])
            for key in ('semantic_source_mutations_detected','ast_mutations_detected','unconsumed_suffix_mutations_rejected','late_or_duplicate_domain_mutations_rejected','reserved_or_duplicate_alias_mutations_rejected','uncertain_context_mutations_rejected'):self.assertEqual(result[key],133)

if __name__=='__main__':unittest.main()
