"""Byte preservation and rejected mutations for the small browser source ZIP."""
import copy
import hashlib
import io
import json
import unittest
import zipfile
from lean_browser_sources import build,verify

class BrowserSourcesTests(unittest.TestCase):
    def fixture(self):
        raws={'book/Main.lean':b'\xef\xbb\xbfimport Helper\r\n-- \xce\xb1\r\nexample : True := by trivial\r\n',
              'book/Helper.lean':b'def value : Nat := 1\n',
              'book/LICENSE_NOTICE.md':b'Original attribution and license\n',
              'book/lakefile.toml':b'name = "retained_project"\n'}
        c=dict(source_revision='a'*40,inputs={p:dict(sha256=hashlib.sha256(raw).hexdigest(),size=len(raw),work='book') for p,raw in raws.items()})
        b=io.BytesIO()
        with zipfile.ZipFile(b,'w',zipfile.ZIP_DEFLATED) as z:
            z.writestr('LICENSE.md',b'Repository license\n');z.writestr('CATALOG.json',json.dumps(c))
            for p,raw in raws.items():z.writestr('inputs/'+p,raw)
        raw=b.getvalue();offline=dict(size=len(raw),sha256=hashlib.sha256(raw).hexdigest())
        inputs={p:r for p,r in c['inputs'].items() if p.endswith('.lean')}
        return raw,c,inputs,offline,raws

    def test_subset_is_deterministic_keeps_unicode_line_endings_and_all_licenses(self):
        raw,c,inputs,offline,raws=self.fixture()
        with zipfile.ZipFile(io.BytesIO(raw)) as complete:
            a,record=build(complete,c,inputs,offline,'a'*40);b,_=build(complete,c,inputs,offline,'a'*40)
            self.assertEqual(a,b);self.assertEqual((record['sources'],record['licenses']),(2,1))
            with zipfile.ZipFile(io.BytesIO(a)) as z:
                self.assertNotIn('inputs/book/lakefile.toml',z.namelist())
                for p in [*inputs,'book/LICENSE_NOTICE.md']:self.assertEqual(z.read('inputs/'+p),raws[p])
            self.assertEqual(complete.read('inputs/book/lakefile.toml'),raws['book/lakefile.toml'])

    def test_mutations_cannot_remove_sources_licenses_or_change_verified_bytes(self):
        raw,c,inputs,offline,_=self.fixture()
        with zipfile.ZipFile(io.BytesIO(raw)) as complete:
            good,_=build(complete,c,inputs,offline,'a'*40)
            with zipfile.ZipFile(io.BytesIO(good)) as z:members={n:z.read(n) for n in z.namelist()}
            for case in ['missing-source','missing-license','changed-source','changed-manifest','extra-source','unsafe-source','duplicate-source']:
                values=dict(members)
                if case=='missing-source':del values['inputs/book/Helper.lean']
                elif case=='missing-license':del values['inputs/book/LICENSE_NOTICE.md']
                elif case=='changed-source':values['inputs/book/Main.lean']+=b'-- changed'
                elif case=='changed-manifest':values['SOURCE.json']=b'{}'
                elif case=='extra-source':values['inputs/unselected.lean']=b'example : True := by trivial'
                elif case=='unsafe-source':values['../unsafe.lean']=b'unsafe'
                b=io.BytesIO()
                with zipfile.ZipFile(b,'w',zipfile.ZIP_DEFLATED) as z:
                    for n,v in values.items():z.writestr(n,v)
                    if case=='duplicate-source':z.writestr('inputs/book/Helper.lean',b'duplicate')
                with self.subTest(case=case),self.assertRaises(ValueError):verify(complete,b.getvalue(),c,inputs,offline,'a'*40)

    def test_incorrect_member_metadata_and_revision_fail_before_packaging(self):
        raw,c,inputs,offline,_=self.fixture()
        with zipfile.ZipFile(io.BytesIO(raw)) as complete:
            changed=copy.deepcopy(inputs);changed['book/Main.lean']['sha256']='0'*64
            with self.assertRaisesRegex(ValueError,'identity differs'):build(complete,c,changed,offline,'a'*40)
            with self.assertRaisesRegex(ValueError,'revision differs'):build(complete,c,inputs,offline,'b'*40)

if __name__=='__main__':unittest.main()
