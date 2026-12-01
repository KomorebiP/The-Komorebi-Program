"""SFA-04 source context, rejection and receipt regression checks. Komorebi P."""
import json,tempfile,unittest
from pathlib import Path
from sequence_formula_blocks import formula_blocks,block_parts,scan_source,PARSER_PROFILE
from oeis_formula_database import connect,parse_seq,store_seq
from oeis_formula_discovery import normalize_oeis,extract_simple_terms
FIXTURES=Path(__file__).parent/'fixtures/sequence_context_sfa04.json'
RAW='%I A999990\n%N A999990 Squares\n%O A999990 0,1\n%S A999990 '+','.join(str(n*n) for n in range(20))+'\n%F A999990 a(n)=n^2.\n'
class Context(unittest.TestCase):
 def test_shared_structural_cases(self):
  for c in json.loads(FIXTURES.read_text()):
   with self.subTest(case=c['id']):
    blocks=formula_blocks(c['lines']);self.assertEqual([[b['first'],b['last']] for b in blocks],c['groups'])
    self.assertEqual([l for b in blocks for l in b['lines']],c['lines'])
    self.assertEqual([l for b in blocks for p in block_parts(b) for l in p['lines']],c['lines'])
    if c['roles']:self.assertEqual([p['role'] for b in blocks for p in block_parts(b)],c['roles'])
    if c['diagnostics'] is not None:self.assertEqual([b['diagnostics'] for b in blocks],c['diagnostics'])
  self.assertEqual(scan_source('()[]{}')['brackets'],list('()[]{}'))
 def test_invalid_physical_order(self):
  for lines in [[dict(line=1,body='x'),dict(line=1,body='y')],[dict(line=-1,body='x')],[dict(line=True,body='x')]]:
   with self.assertRaises(ValueError):formula_blocks(lines)
 def test_all_recognized_condition_headers_are_bound_before_normalization(self):
  for word in ['For','where','with','if','when','provided','assuming','unless']:
   for end in ['',':']:
    raw=RAW.replace('%F A999990 a(n)',f'%F A999990 {word} n >= 5{end}\n%F A999990 a(n)')
    with self.subTest(header=word+end),tempfile.TemporaryDirectory() as temp:
     db=connect(Path(temp)/'test.sqlite');store_seq(db,parse_seq(raw),raw);report=normalize_oeis(db);db.close()
     self.assertEqual(report['parsed_candidates'],0);self.assertEqual(report['contextual_blocks_retained'],1)
 def test_conditions_checked_before_sentence_or_citation_truncation(self):
  for text in ['a(n)=n^2. for n>=5','a(n)=n^2; with n>=5','For n>=5: a(n)=n^2.','Formula for n>=5: a(n)=n^2.','a(n)=n^2. - _Example_, Jan 01 2000 for n>=5','a(n)=n^2. a(0)=1.','a(n)=n^2. n>=5.','a(n)=n^2. Except n=0.','a(n)=n^2. - _Example_, Jan 01 2000 for n>=5. - _Other_, Jan 01 2001']:
   with self.subTest(text=text):self.assertEqual(extract_simple_terms(text),[])
  self.assertEqual(len(extract_simple_terms('a(n)=n^2. - _For_, Jan 01 2000')),1)
 def test_mutated_receipts_rejected_before_candidate_deletion(self):
  mutations=[("expression=expression||' forged'",()),("source_sha256=?",('0'*64,)),('first_line=first_line+1',()),("structure_json=?",(json.dumps(dict(reason='source entry',closed=False,profile=PARSER_PROFILE,diagnostics=[])),))]
  for change,args in mutations:
   with self.subTest(change=change),tempfile.TemporaryDirectory() as temp:
    db=connect(Path(temp)/'test.sqlite');self.addCleanup(db.close);store_seq(db,parse_seq(RAW),RAW);normalize_oeis(db)
    prior=db.execute("SELECT formula_id,verification FROM formulas WHERE origin='oeis_normalized'").fetchall();self.assertEqual(len(prior),1)
    db.execute('UPDATE source_formula_blocks SET '+change,args)
    with self.assertRaisesRegex(ValueError,'Source block'):normalize_oeis(db)
    self.assertEqual(db.execute("SELECT formula_id,verification FROM formulas WHERE origin='oeis_normalized'").fetchall(),prior)
    db.close()
 def test_old_profile_declined_and_reingest_invalidates_derived_candidates(self):
  with tempfile.TemporaryDirectory() as temp:
   db=connect(Path(temp)/'test.sqlite');self.addCleanup(db.close);store_seq(db,parse_seq(RAW),RAW);normalize_oeis(db)
   physical=db.execute("SELECT formula_id FROM formulas WHERE origin='oeis_formula'").fetchall()
   db.execute("UPDATE source_formula_blocks SET structure_json=?",(json.dumps(dict(reason='source entry',closed=True)),))
   report=normalize_oeis(db);self.assertEqual(report['stale_source_blocks'],1);self.assertEqual(report['parsed_candidates'],0)
   self.assertEqual(store_seq(db,parse_seq(RAW),RAW),'unchanged');self.assertEqual(normalize_oeis(db)['finite_checked'],1)
   db.execute("UPDATE source_formula_blocks SET structure_json=?",(json.dumps(dict(reason='source entry',closed=True,profile='SFA-04:connected-context-v1',diagnostics=[])),));store_seq(db,parse_seq(RAW),RAW)
   self.assertEqual(db.execute("SELECT count(*) FROM formulas WHERE origin='oeis_normalized'").fetchone()[0],0)
   self.assertEqual(db.execute("SELECT formula_id FROM formulas WHERE origin='oeis_formula'").fetchall(),physical)
   db.close()
if __name__=='__main__':unittest.main()
