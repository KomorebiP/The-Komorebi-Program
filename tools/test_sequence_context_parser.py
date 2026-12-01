"""Bounded scalar-context semantics and rejected mutations. Komorebi P."""
from copy import deepcopy
from fractions import Fraction as Q
import unittest
from sequence_context_parser import parse_context,evaluate_tree,expand_aliases,Rejected,UnsupportedEvaluation

class ContextParserTests(unittest.TestCase):
    def test_variable_aliases_chains_and_forward_references(self):
        p=parse_context('a(n)=r+s where r=t*n, t=2, s=n+1, for n>=0',0)
        self.assertEqual([a['name'] for a in p['aliases']],['r','t','s'])
        defs={a['name']:a['ast'] for a in p['aliases']}
        for n in range(32):
            self.assertEqual(evaluate_tree(p['expression_ast'],n,defs),3*n+1)
            self.assertEqual(evaluate_tree(p['expanded_ast'],n),3*n+1)

    def test_exact_rational_intermediates_floor_and_mod(self):
        cases=[('a(n)=r*(r+1)/2 where r=floor(n/2)',lambda n:(n//2)*(n//2+1)//2),
               ('a(n)=0.5*r*(r+1) where r=n',lambda n:n*(n+1)//2),
               ('a(n)=r where r=ceiling(-n/3)',lambda n:-((-(-n))//3)),
               ('a(n)=r where r=(n+3) mod 4',lambda n:(n+3)%4)]
        for source,expected in cases:
            p=parse_context(source,0)
            for n in range(24):self.assertEqual(evaluate_tree(p['expanded_ast'],n),expected(n),source)

    def test_domain_is_not_extended_to_earlier_source_indices(self):
        for source,offset,first,tail in [('For n >= 3, a(n)=n^2',0,'3',True),('a(n)=n^2, n>2',0,'3',True),('a(n)=n^2 for n>=0',4,'4',False),('For n > -3: a(n)=n^2',-4,'-2',True)]:
            p=parse_context(source,offset);self.assertEqual(p['domain']['first_index'],first);self.assertEqual(p['domain']['tail_only'],tail);self.assertEqual(p['domain']['archived_offset'],str(offset))
        huge=9007199254740993;p=parse_context('a(n)=n, n>=0',huge);self.assertEqual(p['domain']['first_index'],str(huge))
        with self.assertRaises(UnsupportedEvaluation):evaluate_tree(p['expanded_ast'],huge)

    def test_complete_consumption_citation_and_source_spans(self):
        p=parse_context('a(n)=r+1 where r=n^2. - _Author_, Dec 01 2026',0)
        self.assertEqual(p['attribution'],'- _Author_, Dec 01 2026');self.assertEqual(p['expression_source'],'r+1')
        for alias in p['aliases']:self.assertEqual(p['math_source'][slice(*alias['span'])].strip(),alias['source'])
        for source in ['a(n)=n for n>=0. - _Author_, Dec 01 2026; except n=7','a(n)=n for n>=0 END + 1','a(n)=n for n>=0 junk','a(n)=n for n>=0,','a(n)=n for n>=0; a(0)=7']:
            with self.assertRaises(Rejected):parse_context(source,0)

    def test_cycles_unused_and_undefined_aliases_reject(self):
        for source in ['a(n)=r where r=r+1','a(n)=r where r=s,s=r','a(n)=r where r=x','a(n)=n where r=1/0','a(n)=r where r=n, r=n+1','a(n)=n where n=2','a(n)=f(n) where f=n','a(n)=r where r=n, s=1']:
            with self.assertRaises(Rejected):parse_context(source,0)

    def test_no_simplification_hides_partial_domains(self):
        for source in ['a(n)=0*r where r=1/(n-1)','a(n)=r-r where r=1/(n-1)','a(n)=r^0 where r=1/(n-1)']:
            p=parse_context(source,0)
            with self.assertRaises(UnsupportedEvaluation):evaluate_tree(p['expanded_ast'],1)
            defs={a['name']:a['ast'] for a in p['aliases']}
            with self.assertRaises(UnsupportedEvaluation):evaluate_tree(p['expression_ast'],1,defs)

    def test_precedence_and_case_are_declared_not_guessed(self):
        for expr,value in [('-2^2',-4),('(-2)^2',4),('2^3^2',512),('2/3n',Q(2)),('n!',6)]:
            p=parse_context('a(n)=r where r='+expr,0);self.assertEqual(evaluate_tree(p['expanded_ast'],3),value)
        p=parse_context('a(n)=r+R where r=n, R=2*n',0);self.assertEqual(evaluate_tree(p['expanded_ast'],3),9)
        with self.assertRaises(Rejected):parse_context('a(N)=N, N>=0',0)

    def test_unknown_conditions_functions_and_unsafe_syntax_reject(self):
        for source in ['a(n)=n for odd n','a(n)=n, n>=0, n>=1','a(n)=n, n<=5','a(n)=n where r=n','a(n)=__import__(n) for n>=0','a(n)=log(n) for n>=1','a(n)=n if n>=0','a(n)=n for n>=1/2','a(n)=n, n>=0 (End)','Conjecture: a(n)=n for n>=0']:
            with self.assertRaises(Rejected):parse_context(source,0)

    def test_bounds_and_nonrational_values_do_not_turn_into_approximations(self):
        for source in ['a(n)=r where r=2^(2^n)','a(n)=r where r=factorial(n^2)','a(n)=r where r=sqrt(2)','a(n)=r where r=sqrt(-1)']:
            p=parse_context(source,0)
            with self.assertRaises(UnsupportedEvaluation):evaluate_tree(p['expanded_ast'],32)
        p=parse_context('a(n)=r where r=sqrt(9/16)',0);self.assertEqual(evaluate_tree(p['expanded_ast'],0),Q(3,4))
        for offset in (True,1.5):
            with self.assertRaises(Rejected):parse_context('a(n)=n,n>=0',offset)

    def test_expansion_cap_is_checked_before_materialization(self):
        source='a(n)=j where '+','.join(name+'='+('+'.join([previous]*8)) for name,previous in zip('bcdefghj',['n',*'bcdefgh']))
        with self.assertRaisesRegex(Rejected,'size cap'):parse_context(source,0)

if __name__=='__main__':unittest.main()
