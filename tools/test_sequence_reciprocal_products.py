"""Independent fixed-power coefficients and preserved catalogue. Komorebi P."""
from copy import deepcopy
from math import comb
from pathlib import Path
import hashlib,json,unittest
from sequence_reciprocal_products import product_formula,product_relations,worked_rows

from check_sequence_reciprocal_products import independent_power,strip_products

def catalogue():
    from sequence_atlas import catalogue as base
    from sequence_library import library_entries
    return library_entries(base())

class ReciprocalProducts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):cls.rows=catalogue();cls.lookup={r['id']:r for r in cls.rows};cls.edges=product_relations(cls.rows)

    def test_all_120_parameter_windows_against_separate_inverse_series(self):
        cases=[r for r in self.rows if r['kind'] in ('reciprocal','reciprocal power')]
        self.assertEqual(len(cases),120)
        for row in cases:self.assertEqual(tuple(map(int,row['terms'][:24])),independent_power(row['N'],row['power']),row['id'])

    def test_all_105_products_at_every_index_zero_through_23(self):
        self.assertEqual(len(self.edges),105)
        for edge in self.edges:
            a,b=(self.lookup[i] for i in edge['input_ids']);c=self.lookup[edge['target_id']];N=c['N']
            for n in range(24):
                actual=sum(comb(N*n,N*k)*int(a['terms'][k])*int(b['terms'][n-k]) for k in range(n+1))
                self.assertEqual(actual,independent_power(N,c['power'])[n],(edge['key'],n))

    def test_worked_rows_retain_both_factors_and_exact_binomial_weights(self):
        self.assertEqual(sum(len(worked_rows(e,self.lookup)) for e in self.edges),840)
        edge=self.edges[0];self.assertEqual(edge['input_ids'],['KSEQ-000001','KSEQ-000001'])
        row=worked_rows(edge,self.lookup)[2]
        self.assertEqual(row['value'],'16');self.assertEqual([t['coefficient'] for t in row['terms']],['1','6','1'])

    def test_wrong_weight_missing_factor_wrong_index_and_sign_reject(self):
        edge=self.edges[0]
        for change in [lambda e:e['examples'][2]['summands'][1].update(coefficient='2'),lambda e:e['examples'][2]['summands'].pop(),lambda e:e['examples'][2]['summands'][1].update(right_index=0),lambda e:e['examples'][2]['summands'][1].update(coefficient='-6'),lambda e:e.update(degree_multiplier=3)]:
            wrong=deepcopy(edge);change(wrong)
            with self.assertRaises(ValueError):worked_rows(wrong,self.lookup)
        self.assertNotEqual(sum(int(self.lookup[edge['input_ids'][0]]['terms'][k])*int(self.lookup[edge['input_ids'][1]]['terms'][2-k]) for k in range(3)),16)

    def test_no_new_records_and_complete_predecessor_preservation(self):
        self.assertEqual(len(self.rows),2394);self.assertEqual(sum(len(r['formulas']) for r in self.rows),9362)
        self.assertEqual(sum(len(r.get('library_relations',[])) for r in self.rows),200)
        forms=[f for r in self.rows for f in r['formulas'] if f.get('id','').startswith('SFA-07:')]
        self.assertEqual(len(forms),105);self.assertEqual(len({f['id'] for f in forms}),105)
        raw=json.dumps(strip_products([r for r in self.rows if not r.get('recurrence_channel_addition') and not r.get('prefix_sum_addition') and not r.get('interleave_addition')]),ensure_ascii=False,sort_keys=True,separators=(',',':')).encode()
        pin=json.loads((Path(__file__).parent/'fixtures/sequence-reciprocal-products-predecessor.json').read_bytes())
        self.assertEqual(hashlib.sha256(raw).hexdigest(),pin['sha256'])

    def test_static_research_edges_keep_both_inputs_and_worked_rows(self):
        from sequence_research_notes import research_connections,worked_example_block,entry_details
        edges=[e for e in research_connections()['edges'] if e['key'].startswith('SFA-07:')]
        self.assertEqual(len(edges),105)
        self.assertTrue(all(len(e['inputs'])==2 and len(e['worked_examples'])==8 and not e['reversible'] for e in edges))
        html=worked_example_block(edges[0]);self.assertIn('a(1) × b(1)',html);self.assertIn('c(n)',html)
        html=entry_details(self.lookup['KSEQ-000001']);self.assertIn('Inputs a and b; output c.',html)
        second_input_only=next(e for e in edges if e['inputs'][0]!=e['inputs'][1]);self.assertIn(second_input_only['target'],html)

    def test_bounds_and_incomplete_parameter_sets_reject(self):
        for N,r in [(True,2),(1,2),(17,2),(2,1),(2,9),(2,2.0)]:
            with self.assertRaises(ValueError):product_formula(N,r)
        with self.assertRaises(ValueError):product_relations([r for r in self.rows if r['id']!='KSEQ-000001'])
        with self.assertRaises(ValueError):product_relations(self.rows+[self.lookup['KSEQ-000001']])

    def test_base_downloads_retain_every_displayed_representation(self):
        from sequence_atlas import catalogue,record_export
        for entry in catalogue():
            before=deepcopy(entry);export=record_export(entry)
            self.assertEqual(export['formulas'],self.lookup[entry['id']]['formulas'])
            self.assertEqual(export['terms'],entry['terms']);self.assertEqual(entry,before)

if __name__=='__main__':unittest.main()
