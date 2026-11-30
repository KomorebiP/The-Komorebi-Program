"""Old URLs conserve state and no-JavaScript access to one interface."""
import pathlib,tempfile,unittest
from sequence_workspace_routes import ROUTES,workspace_link,integrate_links,build_routes

class RouteTests(unittest.TestCase):
 def test_only_local_interactive_links_are_integrated(self):
  self.assertEqual(workspace_link('sequence-compare.html#comparison'),'#comparison')
  self.assertEqual(workspace_link('sequence-network.html?q=A000045&amp;x=1#sequence-network'),'sequence-library.html?network=A000045&amp;x=1#sequence-network')
  for value in ['https://oeis.org/A000045','sequence-closed-forms.html#proof','downloads/archive.zip','../sequence-compare.html']:
   self.assertEqual(workspace_link(value),value)
  source='<p>a(n)=1</p><a href="sequence-workspace.html#research-notebooks">Save</a>'
  self.assertEqual(integrate_links(source),'<p>a(n)=1</p><a href="#research-notebooks">Save</a>')
 def test_every_old_route_has_one_static_destination_and_no_old_tool_markup(self):
  class Site:
   root=pathlib.Path(__file__).resolve().parents[1]
   def write(self,name,body):
    target=self.output/name;target.parent.mkdir(parents=True,exist_ok=True);target.write_text(body,encoding='utf-8')
   def page(self,name,title,body):self.pages[name]=body
  with tempfile.TemporaryDirectory() as directory:
   site=Site();site.output=pathlib.Path(directory);site.pages={};build_routes(site,None)
   self.assertEqual(set(site.pages),set(ROUTES))
   for route,(anchor,_) in ROUTES.items():
    body=site.pages[route];self.assertIn('href="sequence-library.html#'+anchor+'"',body);self.assertIn('id="'+anchor+'"',body)
    self.assertNotIn('data-library',body);self.assertNotIn('<form',body);self.assertIn('<noscript>',body)

if __name__=='__main__':unittest.main()
