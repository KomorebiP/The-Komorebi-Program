"""Source-name projection and preserved data identities. Author: Komorebi P."""
from pathlib import Path
import json,tempfile,unittest
from graph_formula_atlas import PreviewSite
from sequence_contextual_reading import build,load,EDITION

class FormulaSearchProjection(unittest.TestCase):
    def test_names_and_records_come_from_the_same_authenticated_edition(self):
        root=Path(__file__).resolve().parents[1]
        with tempfile.TemporaryDirectory() as td:
            site=PreviewSite(root,Path(td));report=build(site);data=json.loads((site.output/'assets/sequence-contextual-formulas.json').read_bytes())
            self.assertEqual(data['records'],load(root));self.assertEqual(report,dict(records=839,labels=826,certified_models=666));self.assertEqual(len(data['source_names']),826)
            owners=[json.loads(x) for x in (root/EDITION/'data/sources.jsonl').read_text(encoding='utf-8').splitlines()]
            self.assertEqual(data['source_names'],{r['id']:r['name'] for r in owners});self.assertEqual(data['source_identity'],'CONDITIONAL');self.assertEqual(data['new_oeis_admissions'],0)

if __name__=='__main__':unittest.main()
