import json,unittest
from check_sequence_research_publication import EXPECTED,validate_pages

def fixture():
 pages={k:' '.join(v) for k,v in EXPECTED.items()}
 pages['sequence-network.html']='<a id="sequence-route-target" href="sequence-library.html#sequence-network">Open formula connections</a><script src="assets/sequence-route-compat.mjs"></script>'
 pages['sequence-library.html']='<section id="sequence-network"></section><a href="collection/DIRECTIONAL_GHOSTS.html">Precision-aware transfer research</a>'
 pages['build-info.json']=pages['build-info-after.json']=json.dumps(dict(collection_revision='fixture-revision'))
 return pages

class PublicationTests(unittest.TestCase):
 def test_consolidated_route_and_complete_research_pass(self):self.assertEqual(validate_pages(fixture(),'fixture-revision'),[])
 def test_route_anchor_and_research_link_are_required(self):
  for path,old,new in [('sequence-network.html','href="sequence-library.html#sequence-network"','href="elsewhere.html"'),('sequence-library.html','id="sequence-network"','id="retired"'),('sequence-library.html','href="collection/DIRECTIONAL_GHOSTS.html"','data-text="collection/DIRECTIONAL_GHOSTS.html"')]:
   with self.subTest(old=old):
    pages=fixture();pages[path]=pages[path].replace(old,new);self.assertTrue(validate_pages(pages,'fixture-revision'))
 def test_every_original_research_and_asset_assertion_remains_required(self):
  for path,terms in EXPECTED.items():
   if path in ['sequence-network.html','sequence-library.html']:continue
   for term in terms:
    with self.subTest(path=path,term=term):
     pages=fixture();pages[path]=pages[path].replace(term,'REMOVED');self.assertTrue(validate_pages(pages,'fixture-revision'))
 def test_revision_markers_must_match_and_remain_stable(self):
  for marker in ['build-info.json','build-info-after.json']:
   pages=fixture();pages[marker]=json.dumps(dict(collection_revision='different'));self.assertTrue(validate_pages(pages,'fixture-revision'))

if __name__=='__main__':unittest.main()
