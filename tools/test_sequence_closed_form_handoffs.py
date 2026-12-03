"""Cross-check all curated closed-form calculator presets against exact source terms.

Author: Komorebi P.
The Python catalogue and browser BigInt engine are independent implementations.
Their finite equality is a regression test, not a claim of historical novelty.
"""
import json
from pathlib import Path
import subprocess
import sys
import unittest

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'tools'))
from sequence_formula_catalogue import expanded_catalogue


class ExactCalculatorHandoffTests(unittest.TestCase):
    def test_all_closed_form_parameter_presets_match_retained_integer_windows(self):
        closed=[row for row in expanded_catalogue()
                if row.get('closed_form_collection')]
        self.assertEqual(len(closed),102)
        authored=[row for row in closed if row.get('authored_kernel_addition')]
        self.assertEqual(len(authored),25)
        for row in authored:
            self.assertNotIn('calculator',row,row['id'])
            self.assertEqual(len(row['formulas']),{3:6,4:7,5:7,6:7,12:6,13:6,22:6,24:6,15:5,16:5,20:5,29:4,31:4,32:7}.get(row['source_example'],5))
            self.assertEqual(len(row['terms']),24)
        channels=[row for row in closed if row.get('recurrence_channel_addition')]
        self.assertEqual(len(channels),12)
        for row in channels:
            self.assertNotIn('calculator',row,row['id'])
            self.assertEqual(row['construction_parameters']['kind'],'recurrence')
            self.assertEqual(len(row['formulas']),4)
            self.assertEqual(len(row['terms']),24)
        prefixes=[row for row in closed if row.get('prefix_sum_addition')]
        self.assertEqual(len(prefixes),12)
        for row in prefixes:
            self.assertEqual(row['construction_parameters']['kind'],'prefix')
            self.assertEqual(len(row['formulas']),5)
            self.assertEqual(len(row['terms']),24)
        alternating=[row for row in closed if row.get('interleave_addition')]
        self.assertEqual(len(alternating),12)
        for row in alternating:
            self.assertEqual(row['construction_parameters']['kind'],'interleave')
            self.assertEqual(len(row['formulas']),5)
            self.assertEqual(len(row['terms']),24)
        records=[row for row in closed if not row.get('authored_kernel_addition') and not row.get('recurrence_channel_addition') and not row.get('prefix_sum_addition') and not row.get('interleave_addition')]
        self.assertEqual(len(records),41)
        cases=[]
        for row in records:
            self.assertIn('calculator',row,row['id'])
            values=row['terms']
            self.assertEqual(len(values),24)
            cases.append({
                'id':row['id'],
                'offset':row['offset'],
                'calculator':row['calculator'],
                'expected':values[:12],
            })
        self.assertEqual(len({case['id'] for case in cases}),41)
        runner=subprocess.run(
            ['node',str(ROOT/'tools/test_sequence_closed_form_handoffs.mjs')],
            input=json.dumps(cases,separators=(',',':')),text=True,
            capture_output=True,cwd=ROOT,check=False,
        )
        self.assertEqual(runner.returncode,0,runner.stderr or runner.stdout)
        report=json.loads(runner.stdout)
        self.assertEqual(report['records'],41)
        self.assertEqual(report['checked_integer_values'],492)
        self.assertTrue(report['all_exact'])
        self.assertEqual(len(report['modes']),9)


if __name__=='__main__':
    unittest.main()
