"""Full retained-subset audit and provenance mutations. Komorebi P."""
from pathlib import Path
from copy import deepcopy
import unittest
from check_sequence_context_catalogue import audit,read_rows
from sequence_contextual_reading import EDITION,load
from sequence_context_catalogue import condition_headers

class ContextCatalogueTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.root=Path(__file__).resolve().parents[1];cls.rows=load(cls.root);cls.sources=read_rows(cls.root/EDITION/'data/sources.jsonl')
    def test_complete_subset(self):
        report=audit(self.rows,self.sources);self.assertEqual(report['counts'],dict(records=839,source_labels=826,checked_values=19754,alias_substitutions=1340,certified_models=666,phase_certificates=960))
    def test_rejected_mutations(self):
        r=next(r for r in self.rows if r.get('model') and r['parsed']['aliases']);owner=next(s for s in self.sources if s['id']==r['oeis_id'])
        for mutate in [lambda x:x.update(source_identity='EXACT'),lambda x:x['window']['terms'].__setitem__(0,'-999'),lambda x:x['parsed']['domain'].update(first_index='-999'),lambda x:x['source_lines'][0].update(body='a(n) = 0'),lambda x:x['model']['p'].__setitem__(0,str(int(x['model']['p'][0])+1)),lambda x:x.update(source_record_sha256='0'*64),lambda x:x['parsed']['aliases'][0].update(source='999')]:
            changed=deepcopy(r);mutate(changed)
            with self.assertRaises((AssertionError,ValueError,StopIteration)):audit([changed],[owner])
    def test_scope_header_survives_gap(self):
        rows=[dict(line=1,body='For n prime'),dict(line=8,body='a(n)=n, n>=1'),dict(line=9,body='(End)'),dict(line=11,body='a(n)=n, n>=0')]
        self.assertEqual(condition_headers(rows),{1:1,8:1,9:1,11:None})
    def test_data_manifest_rejects_mutation(self):
        import tempfile,json
        with tempfile.TemporaryDirectory() as td:
            d=Path(td)/EDITION;d.mkdir(parents=True);(d/'DATA_SHA256.json').write_text(json.dumps({'files':{'x':{'bytes':1,'sha256':'0'*64}}}));(d/'x').write_text('a')
            with self.assertRaises(ValueError):load(td)

if __name__=='__main__':unittest.main()
