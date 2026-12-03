"""Independent finite checks of authored catalogue additions. Komorebi P."""
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import unittest

from sequence_authored_kernels import (authored_kernel_catalogue,
    authored_kernel_families, KERNELS, BLOCKS, FAMILY_ID)
from sequence_algebraic_kernel_examples import (kernel_generating_coefficients,
    block_generating_polynomials, quadratic_evaluate,
    expanded_example_generating_values)


def independent_values(count=24):
    """Formal GF expansion, separate from the defining-sum record generator."""
    result = {n:kernel_generating_coefficients(phi, denominator=den, count=count)
              for n, (_, phi, den) in KERNELS.items()}
    for n in range(12, 21):
        _, d, r, q, weights, _ = BLOCKS[n]
        result[n] = kernel_generating_coefficients(
            [1]+[0]*(d-1)+[q], weights, [1,r], count)
    ternary = block_generating_polynomials(3, 0, count=count)
    dyadic = block_generating_polynomials(2, 0, count=count)
    result[21] = [sum((m+1)*c for m,c in enumerate(p)) for p in ternary]
    result[22] = [sum(m*c for m,c in enumerate(p)) for p in dyadic]
    result[23] = [2*quadratic_evaluate(p,Fraction(1,2),Fraction(1,2),5)[1]
                  for p in ternary]
    result.update(expanded_example_generating_values(count))
    return result


def compare_rows(rows, expected):
    assert set(expected)=={r['source_example'] for r in rows}
    for row in rows:
        assert list(map(Fraction,row['terms']))==expected[row['source_example']],row['id']
    return sum(len(r['terms']) for r in rows)


class AuthoredKernelTests(unittest.TestCase):
    def test_all_predecessor_records_are_unchanged(self):
        from sequence_atlas import catalogue
        from sequence_library import library_entries
        from check_sequence_reciprocal_products import strip_products
        old=[r for r in strip_products(library_entries(catalogue())) if not r.get('authored_kernel_addition') and not r.get('recurrence_channel_addition') and not r.get('prefix_sum_addition') and not r.get('interleave_addition')]
        raw=json.dumps(old,ensure_ascii=False,sort_keys=True,separators=(',',':')).encode('utf-8')
        self.assertEqual(len(old),2333)
        self.assertEqual(hashlib.sha256(raw).hexdigest(),'b4310846eb8b44c802c6c6340906cc20d8094e42986552f86d9dcc957a3e6ce8')

    def test_all_600_values_against_independent_generating_functions(self):
        self.assertEqual(compare_rows(authored_kernel_catalogue(),independent_values()),600)

    def test_record_domains_formulas_sources_and_initial_zeroes(self):
        rows=authored_kernel_catalogue()
        self.assertEqual(len(rows),25)
        self.assertEqual({r['source_example'] for r in rows},set(range(3,7))|set(range(12,33)))
        for row in rows:
            self.assertEqual(row['id'],'KFOR-AK-'+str(row['source_example']).zfill(2))
            self.assertEqual(row['offset'],0)
            self.assertIsNone(row['oeis'])
            self.assertFalse(row.get('source_claimed_oeis'))
            self.assertEqual(len(row['formulas']),{3:6,4:7,5:7,6:7,12:6,13:6,22:6,24:6,15:5,16:5,20:5,29:4,31:4,32:7}.get(row['source_example'],5))
            self.assertEqual([f['kind'] for f in row['formulas'][:3]],['finite sum','coefficient formula','generating function'])
            self.assertTrue(all(f['latex'] and f['note'] and f['source'].endswith(('AUTHORED_KERNEL_CATALOGUE.md','AUTHORED_KERNEL_RESIDUES.md','AUTHORED_KERNEL_READING.md','AUTHORED_SHIFTED_CONSTRUCTIONS.md')) for f in row['formulas']))
            self.assertTrue(all(str(int(v))==v for v in row['terms']))
        by_id={r['id']:r for r in rows}
        self.assertEqual(by_id['KFOR-AK-23']['terms'][:4],['0','0','0','3'])
        self.assertEqual(by_id['KFOR-AK-25']['terms'][:7],['0','0','0','0','0','0','30'])
        self.assertIn('fixed x',by_id['KFOR-AK-32']['formulas'][2]['note'])

    def test_family_and_main_catalogue_use_the_same_members(self):
        from sequence_atlas import catalogue
        from sequence_library import library_entries
        from sequence_generalized import catalogue as families
        rows=library_entries(catalogue());data=families(rows)
        family=next(f for f in data['families'] if f['id']==FAMILY_ID)
        self.assertEqual(set(family['record_ids']),{r['id'] for r in authored_kernel_catalogue()})
        self.assertEqual(len(rows),2394)
        self.assertEqual(sum(len(r['formulas']) for r in rows),7625)
        self.assertEqual(len(authored_kernel_families()),1)

    def test_existing_oeis_receipt_keeps_new_records_pending(self):
        from sequence_atlas import catalogue
        from sequence_library import library_entries,verified_oeis_coverage,matches_block
        rows=library_entries(catalogue())
        receipt=json.loads((Path(__file__).resolve().parents[1]/'manifests/sequence-library-oeis.json').read_bytes())
        checked=verified_oeis_coverage(rows,receipt)
        self.assertEqual(len(checked),2333)
        for row in rows:
            if row.get('authored_kernel_addition'):
                self.assertNotIn(row['id'],checked)
                self.assertIn('comparison pending',matches_block(row))

    def test_changed_sign_residue_weight_and_index_are_rejected(self):
        from copy import deepcopy
        from sequence_algebraic_kernel_examples import block_values
        expected=independent_values();rows=authored_kernel_catalogue()
        for n,values in [(15,block_values(d=3,r=-1,count=24)),
                         (16,block_values(d=3,r=2,weights=[-1,0,1],count=24)),
                         (21,block_values(d=3,block_weight=lambda m:m,count=24)),
                         (23,expected[23][1:]+[Fraction(0)])]:
            changed=deepcopy(rows);next(r for r in changed if r['source_example']==n)['terms']=list(map(str,values))
            with self.assertRaises(AssertionError):compare_rows(changed,expected)


if __name__=='__main__':unittest.main()
