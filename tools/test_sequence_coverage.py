"""Check exact cohorts, source preservation, browser precision and static access."""
import hashlib,json,tempfile,unittest,zipfile,subprocess,sys
from pathlib import Path
from html.parser import HTMLParser
from graph_formula_atlas import PreviewSite
from sequence_coverage import build,load,EDITION,ARCHIVE
from check_reader_site import Page
ROOT=Path(__file__).resolve().parents[1]
class Inventory(HTMLParser):
    def __init__(self,text):
        super().__init__();self.ids=[];self.labels=set();self.controls=[];self.records=0;self.feed(text)
    def handle_starttag(self,tag,attrs):
        a=dict(attrs)
        if a.get('id'):self.ids.append(a['id'])
        if tag=='label':self.labels.add(a.get('for'))
        if tag in ('input','select'):self.controls.append(a['id'])
        if tag=='details' and a.get('class')=='cov-record':self.records+=1
class CoveragePublication(unittest.TestCase):
    def test_census_sources_and_generated_downloads(self):
        folder,s,models,sources,prior,marginal,union=load(ROOT)
        checked=subprocess.run([sys.executable,'-B',str(folder/'src/verify_package.py')],check=True,capture_output=True,text=True)
        self.assertEqual(json.loads(checked.stdout)['status'],'PASS')
        self.assertEqual(len(union),89491);self.assertEqual(len(prior|marginal),845)
        self.assertFalse({257956,272266,272267,272398}&(prior|marginal))
        with tempfile.TemporaryDirectory() as out:
            site=PreviewSite(ROOT,Path(out));result=build(site)
            page=(site.output/'sequence-coverage.html').read_text(encoding='utf-8')
            inv=Inventory(page)
            self.assertEqual(inv.records,845);self.assertEqual(len(inv.ids),len(set(inv.ids)))
            self.assertTrue(set(inv.controls)<=inv.labels)
            self.assertIn('CONDITIONAL',page);self.assertIn('without JavaScript',page)
            rows=json.loads((site.output/'sequence-coverage/records.json').read_bytes())
            self.assertEqual(sum(r['cohort']=='new' for r in rows),717)
            for r in rows:
                original=sources[int(r['id'][1:])]
                self.assertEqual(r['terms'],[str(x) for x in original['terms']])
                self.assertIsInstance(r['offset'],str)
            self.assertTrue(any(abs(int(t))>2**53 for r in rows for t in r['terms']))
            archive=site.output/ARCHIVE
            self.assertEqual(hashlib.sha256(archive.read_bytes()).hexdigest(),result['archive']['sha256'])
            with zipfile.ZipFile(archive) as z:
                prefix='Komorebi_Restored_Source_Coverage_KCE02/'
                self.assertEqual(z.read(prefix+'data/models.jsonl'),(folder/'data/models.jsonl').read_bytes())
                self.assertEqual(z.read(prefix+'PROOFS.md'),(folder/'PROOFS.md').read_bytes())
            self.assertEqual((site.output/'sequence-coverage/sources/sources.jsonl').read_bytes(),(folder/'data/sources.jsonl').read_bytes())
            self.assertEqual(result['marginal_new_labels'],717)
            self.assertTrue((site.output/'sequence-coverage/proofs.html').is_file())
            for route in ('sequence-coverage.html','sequence-coverage/proofs.html'):
                parsed=Page((site.output/route).read_text(encoding='utf-8'))
                self.assertEqual(parsed.h1,1,route)
                self.assertEqual(parsed.main,1,route)
    def test_frozen_packet_rejects_source_mutation(self):
        import shutil
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);shutil.copytree(ROOT/EDITION,root/EDITION)
            target=root/EDITION/'data/sources.jsonl';target.write_bytes(target.read_bytes()+b'\n')
            with self.assertRaisesRegex(ValueError,'Coverage snapshot changed'):load(root)
if __name__=='__main__':unittest.main()
