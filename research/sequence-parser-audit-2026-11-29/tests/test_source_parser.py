import pathlib,sys,unittest
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parents[1]/'src'))
from source_parser import parse_declaration,Rejected,Parser,END
from source_context import contexts

def c(n,d=1):return ['const',n,d]
def parse(text,offset=0):return parse_declaration(text,offset)['ast']


class SourceParserTests(unittest.TestCase):
    def test_power_associativity_and_unary_sign(self):
        self.assertEqual(parse('a(n)=-2^2'),['neg',['pow',c(2),c(2)]])
        self.assertEqual(parse('a(n)=2^3^2'),['pow',c(2),['pow',c(3),c(2)]])
        self.assertEqual(parse('a(n)=2**-2'),['pow',c(2),['neg',c(2)]])
        self.assertEqual(parse('a(n)=(-2)^2'),['pow',['neg',c(2)],c(2)])

    def test_exact_decimals_and_factorials(self):
        self.assertEqual(parse('a(n)=1.5'),c(3,2))
        self.assertEqual(parse('a(n)=0.125'),c(1,8))
        self.assertEqual(parse('a(n)=-3!^2'),['neg',['pow',['call','factorial',c(3)],c(2)]])

    def test_implicit_multiplication_has_product_precedence(self):
        self.assertEqual(parse('a(n)=2/3n'),['mul',['div',c(2),c(3)],['n']])
        self.assertEqual(parse('a(n)=n(n-3)/2'),['div',['mul',['n'],['sub',['n'],c(3)]],c(2)])
        self.assertEqual(parse('a(n)=1.5 sqrt(n)'),['mul',c(3,2),['call','sqrt',['n']]])

    def test_alias_is_structural_case_sensitive_substitution(self):
        self.assertEqual(parse('a(n)=floor(n*r), where r=(1+sqrt(5))/2'),['call','floor',['mul',['n'],['div',['add',c(1),['call','sqrt',c(5)]],c(2)]]])
        self.assertEqual(parse('a(n)=r+r, r=3'),['add',c(3),c(3)])
        self.assertEqual(parse('a(n)=phi, where phi=3'),c(3))
        with self.assertRaises(Rejected):parse('a(n)=R, where r=3')

    def test_domain_is_anchored_to_archived_offset(self):
        self.assertEqual(parse_declaration('a(n)=n, n>1',2)['source_lower_bound'],2)
        self.assertEqual(parse_declaration('a(n)=n for n>=-1',0)['source_lower_bound'],-1)
        self.assertEqual(parse_declaration('a(n)=r, where r=3, n>=1',1)['source_lower_bound'],1)
        with self.assertRaises(Rejected):parse('a(n)=n, n>0')

    def test_attribution_and_token_spans_are_retained(self):
        text='a(n) = floor(sqrt(n)).  - _Source Author_, Jan 01 2000'
        result=parse_declaration(text,0)
        self.assertEqual(result['attribution'],'- _Source Author_, Jan 01 2000')
        for token in result['tokens']:
            self.assertEqual(result['math_text'][token['start']:token['end']],token['text'])
        self.assertEqual(parse('a(n)=floor(sqrt(n)) (End).'),parse('a(n)=floor(sqrt(n))'))

    def test_complete_suffix_consumption_and_no_sentinel_collision(self):
        for tail in (' END',' END + 1',' END unresolved',' EOF',' EOF junk',' for',' where',',',', n=0',', n>=',', n>=0 extra',', n>=0, n>=0',' unresolved', ' \x00'):
            with self.subTest(tail=tail),self.assertRaises(Rejected):parse('a(n)=floor(sqrt(n))'+tail)
        for text in ('a(n)=r, r=3,','a(n)=n for n>0 extra'):
            with self.subTest(text=text),self.assertRaises(Rejected):parse(text)

    def test_invalid_functions_arity_and_source_execution_are_rejected(self):
        for rhs in ('sqrt()','sqrt(n,2)','floor(n,2)','binomial(n)','unknown(n)','__import__(n)','n;print(n)','n[0]','n.__class__'):
            with self.subTest(rhs=rhs),self.assertRaises(Rejected):parse('a(n)='+rhs)

    def test_alias_capture_chains_and_reservations_are_rejected(self):
        for text in ('a(n)=r, r=n+1','a(n)=r, r=k+1','a(n)=r, r=r+1','a(n)=r, r=s','a(n)=n, n=2','a(n)=r, r=2, s=3','a(n)=n, where beta=3','a(n)=phi(n), where phi=3','a(n)=sqrt(n), where sqrt=3'):
            with self.subTest(text=text),self.assertRaises(Rejected):parse(text)

    def test_uncertain_sources_and_nested_contexts(self):
        with self.assertRaises(Rejected):parse('a(n)=floor(sqrt(n)) (Conjecture)')
        rows=[dict(source_ordinal=i,body=b) for i,b in enumerate(['Conjecture: (Start)','Exact-looking inner note (Start)','a(n)=floor(sqrt(n))','(End)','(End)','a(n)=floor(sqrt(n))'])]
        warnings=contexts(rows)
        self.assertTrue(warnings[2]);self.assertFalse(warnings[5])
        rows=[dict(source_ordinal=i,body=b) for i,b in enumerate(['Empirical:','a(n)=floor(sqrt(n))','(End)','a(n)=floor(sqrt(n))'])]
        self.assertTrue(contexts(rows)[1]);self.assertFalse(contexts(rows)[3])

    def test_explicit_resource_caps(self):
        for text in ('a(n)='+('('*50)+'n'+(')'*50),'a(n)='+('2+'*300)+'2','a(n)='+('1'*257),'a(n)='+('n '*3000)):
            with self.subTest(length=len(text)),self.assertRaises(Rejected):parse(text)

    def test_input_types_and_no_silent_offset_conversion(self):
        for offset in (True,0.0,-1,'0'):
            with self.subTest(offset=offset),self.assertRaises(Rejected):parse('a(n)=n',offset)
        with self.assertRaises(Rejected):parse_declaration(None,0)


if __name__=='__main__':unittest.main()
