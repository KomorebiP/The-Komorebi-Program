"""Reader/package checks for exact quadratic orders and frozen edition integrity."""
import hashlib,json,tempfile,unittest
from pathlib import Path
from types import SimpleNamespace
from zipfile import ZipFile
from io import BytesIO
from check_reader_site import Page
from sequence_quadratic_reading import build,package,FILES
from sequence_final_edition import verify_artifacts
ROOT=Path(__file__).resolve().parents[1]

class QuadraticReadingTests(unittest.TestCase):
    def test_archive_contains_exact_portable_sources(self):
        raw,receipt=package(ROOT)
        self.assertEqual(receipt['sha256'],hashlib.sha256(raw).hexdigest())
        with ZipFile(BytesIO(raw)) as bundle:
            self.assertIsNone(bundle.testzip());self.assertEqual(set(bundle.namelist()),set(FILES)|{'README.txt'})
            for name,digest in receipt['files'].items():self.assertEqual(hashlib.sha256(bundle.read(name)).hexdigest(),digest)
            self.assertTrue(all(i.create_system==3 and not i.filename.startswith('/') and '..' not in Path(i.filename).parts for i in bundle.infolist()))

    def test_reader_has_labelled_calculator_and_static_proof(self):
        with tempfile.TemporaryDirectory() as folder:
            site=SimpleNamespace(root=ROOT,output=Path(folder),search=[])
            def write(path,text):
                target=site.output/path;target.parent.mkdir(parents=True,exist_ok=True);target.write_text(text,encoding='utf-8',newline='\n')
            site.write=write
            def page(path,title,body):site.write(path,'<html lang="en"><head><title>'+title+'</title></head><body><main>'+body+'</main></body></html>')
            site.page=page;build(site)
            source=(site.output/'sequence-quadratic-orders.html').read_text(encoding='utf-8');parsed=Page(source)
            self.assertEqual((parsed.h1,parsed.main),(1,1));self.assertEqual(len(parsed.ids),len(set(parsed.ids)))
            for control in parsed.inputs:self.assertIn(control.get('id'),parsed.labels)
            for text in ['Theorem O','quadratic-order-proof','quadratic-worked-examples','Theorem K supplies the uniform recurrence','Project']:
                if text!='Project':self.assertIn(text,source)
            self.assertEqual(len(site.search),1)

    def test_frozen_paper_artifacts_remain_authenticated(self):
        receipt=verify_artifacts(ROOT)
        self.assertEqual(receipt['files']['PAPER.pdf'],'1e924a0db85658e0493398f27555a56e1f4bac38b7dcf7a18c0e18525be2984b')

if __name__=='__main__':unittest.main()
