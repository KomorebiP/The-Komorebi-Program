"""Original bytes -> connected blocks -> FTS, with provenance rejection. Komorebi P."""
import json,tempfile,unittest
from pathlib import Path
from oeis_formula_database import connect,parse_seq,store_seq
from sequence_formula_blocks import formula_blocks,source_formula_lines
from sequence_formula_retrieval import index_formulas,search,search_blocks
from oeis_formula_discovery import normalize_oeis
RAW='''%I A000045 example
%N A000045 Example
%O A000045 0,1
%S A000045 0,1,1
%F A000045 From _Example_: (Start)
%F A000045 For n >= 0:
%F A000045 a(n) = (n +
%F A000045   1)/2.
%F A000045 (End)
%F A000045 unrelated = 5.
'''
class Ingestion(unittest.TestCase):
 def setUp(self):
  self.temp=tempfile.TemporaryDirectory();self.db=connect(Path(self.temp.name)/'test.sqlite');self.entry=parse_seq(RAW)
 def tearDown(self):self.db.close();self.temp.cleanup()
 def test_original_lines_indent_and_legacy_ids_survive_backfill(self):
  store_seq(self.db,self.entry,RAW);ids=self.db.execute('SELECT formula_id FROM formulas ORDER BY ordinal').fetchall()
  blocks=self.db.execute('SELECT lines_json FROM source_formula_blocks ORDER BY first_line').fetchall();lines=[line for (raw,) in blocks for line in json.loads(raw)]
  self.assertEqual(lines,source_formula_lines(RAW,'A000045'));self.assertEqual(lines[3]['body'],'  1)/2.')
  self.db.execute('DELETE FROM source_formula_blocks');self.assertEqual(store_seq(self.db,self.entry,RAW),'unchanged')
  self.assertEqual(ids,self.db.execute('SELECT formula_id FROM formulas ORDER BY ordinal').fetchall());self.assertEqual(self.db.execute('SELECT count(*) FROM source_formula_blocks').fetchone()[0],2)
 def test_cross_line_search_and_mutated_provenance_rejection(self):
  store_seq(self.db,self.entry,RAW);stats=index_formulas(self.db);self.assertEqual(stats['source_blocks'],2)
  self.assertEqual(search(self.db,'Example AND n'),[])
  found=search_blocks(self.db,'Example AND n');self.assertEqual(len(found),1);self.assertEqual(found[0]['first_line'],5);self.assertEqual(found[0]['last_line'],9);self.assertEqual(found[0]['verification'],'source_structure_only')
  self.db.execute("UPDATE source_formula_blocks SET expression=expression||' FORGED' WHERE first_line=5");index_formulas(self.db)
  with self.assertRaisesRegex(ValueError,'provenance/content mismatch'):search_blocks(self.db,'FORGED')
 def test_changed_source_invalidates_blocks_and_search_receipts(self):
  store_seq(self.db,self.entry,RAW);index_formulas(self.db);old=search_blocks(self.db,'Example AND n')[0]['block_id'];changed=RAW.replace('n +','n -')
  store_seq(self.db,parse_seq(changed),changed);index_formulas(self.db);new=search_blocks(self.db,'Example AND n')[0]['block_id'];self.assertNotEqual(old,new)
 def test_gap_and_unclosed_block_are_explicit(self):
  lines=[dict(line=1,body='(Start)'),dict(line=2,body='a(n)=n'),dict(line=4,body='b(n)=n')];blocks=formula_blocks(lines)
  self.assertEqual(len(blocks),2);self.assertFalse(blocks[0]['closed']);self.assertEqual([l for b in blocks for l in b['lines']],lines)
 def test_multiline_normalization_retains_source_link_and_declines_guarded_context(self):
  raw='%I A999990\n%N A999990 Triangular test\n%O A999990 0,1\n%S A999990 '+','.join(str(n*(n+1)//2) for n in range(20))+'\n%F A999990 a(n) = (n +\n%F A999990   1)*n/2.\n'
  store_seq(self.db,parse_seq(raw),raw);report=normalize_oeis(self.db);self.assertEqual(report['finite_checked'],1)
  row=self.db.execute('SELECT f.proof_status,b.expression FROM formula_source_blocks s JOIN formulas f USING(formula_id) JOIN source_formula_blocks b USING(block_id)').fetchone()
  self.assertEqual(row,('unassessed','a(n) = (n +\n  1)*n/2.'))
  changed=raw.replace('%F A999990 a(n)', '%F A999990 For n >= 5:\n%F A999990 a(n)')
  store_seq(self.db,parse_seq(changed),changed);report=normalize_oeis(self.db);self.assertEqual(report['parsed_candidates'],0);self.assertEqual(report['contextual_blocks_retained'],1)
if __name__=='__main__':unittest.main()
