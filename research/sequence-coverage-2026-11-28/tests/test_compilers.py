import pathlib,sys,unittest,math
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parents[1]/'src'))
from expressions import *
from recurrences import compile_recurrence
from rational_sources import compile_rational
from finite_sums import compile_sum,guard2
from egf_sources import compile_egf,certify,coefficients
from independent_math import rational_coefficient
from source_context import uncertain_contexts

class CompilerControls(unittest.TestCase):
    def test_source_uncertainty_scope(self):
        def rows(a):return [{'body':v,'source_ordinal':j} for j,v in enumerate(a)]
        c=uncertain_contexts(rows(['Conjectures:','  a(n)=2*a(n-1)','  G.f.: 1/(1-2*x)']))
        self.assertTrue(c[1]);self.assertTrue(c[2])
        c=uncertain_contexts(rows(['Conjectures from _A_: (Start)','a(n)=n','(End)','a(n)=n+1']))
        self.assertTrue(c[1]);self.assertFalse(c[3])
    def test_independent_rational_extraction(self):
        import sympy as S
        self.assertEqual(rational_coefficient([1],[1,-1,-1],1000),int(S.fibonacci(1001)))
        self.assertEqual(rational_coefficient([7],[1,-2],5000),7*2**5000)
        for n in range(20):self.assertEqual(rational_coefficient([2,3,4],[1],n),[2,3,4][n] if n<3 else 0)
    def ev(self,s,n):return evaluate(parse(s),n,lambda *_: (_ for _ in ()).throw(AssertionError()))
    def test_precedence(self):
        for s,v in [('2n+1',15),('-2^2',-4),('2^3^2',512),('3!+2(4+1)',16),('7/2*2',7),('floor(-7/2)',-4),('ceil(-7/2)',-3)]:self.assertEqual(self.ev(s,7),v,s)
    def test_integer_polynomial_is_symbolic(self):
        x=parse('n(n+1)(n+2)/6');self.assertEqual(validate(x,0,{}),'Z')
        for n in range(60):self.assertEqual(self.ev('n(n+1)(n+2)/6',n),math.comb(n+2,3))
        self.assertEqual(validate(parse('n/2'),0,{}),'Q')
    def test_domains_and_uncertainty(self):
        for s in ['1/(n-7)','factorial(n-1)','2^(n-3)','phi(n)']:
            with self.assertRaises(Reject):validate(parse(s),0,{})
        for s in ['a(n)=n. Conjectured.','a(n)=n for n>=4','a(n)=n; otherwise 0']:
            with self.assertRaises(Reject):direct(s)
    def test_nested_dependencies(self):
        self.assertEqual(dependencies(parse('A000040(A000720(n))')),{40,720})
    def test_causal_controls(self):
        terms=[0,1,1,2,3,5,8,13,21]
        r=compile_recurrence('a(n)=a(n-1)+a(n-2), n>=2',999999,0,terms,{})
        self.assertEqual(r['initial_values'],[0,1])
        for s in ['a(n)=a(n-1)+A999999(n+1)','a(n)=a(n-1)/2','a(n)=a(n-1), n>=2, a(0)=9']:
            with self.assertRaises(Reject):compile_recurrence(s,999999,0,terms,{})
    def test_triangular_sum(self):
        x=compile_sum('a(n)=Sum_{k=0..n} binomial(n,k)^2');self.assertEqual(validate(x,0,{}),'Z')
        for n in range(30):self.assertEqual(evaluate(x,n,None),math.comb(2*n,n))
        # The upper k endpoint grows with n; a fixed-window check is insufficient.
        self.assertFalse(guard2(parse('10-k'),0,0,0))
        self.assertTrue(guard2(parse('n-k'),0,0,0))
        with self.assertRaises(Reject):validate(compile_sum('a(n)=sum(1/(n-k), k=0..n)'),0,{})
    def test_scaled_sum_domain(self):
        import sympy as S
        x=compile_sum('a(n)=Sum_{k=0..floor(n/2)} binomial(n-k,k)');self.assertEqual(validate(x,0,{}),'Z')
        for n in range(50):self.assertEqual(evaluate(x,n,None),int(S.fibonacci(n+1)))
        self.assertFalse(guard2(parse('n-3k'),0,0,0,d=2))
        self.assertTrue(guard2(parse('n-2k'),0,0,0,d=2))
        for d in range(2,8):
            for A in range(-2,3):
                for B in range(-3,4):
                    x=parse(f'({A})n+({B})k+4')
                    if guard2(x,2,1,1,d=d):
                        for n in range(2,40):
                            for k in range(1,(n+1)//d+1):self.assertGreaterEqual(A*n+B*k+4,0)
    def test_guard_exhaustive_negative_controls(self):
        checked=0
        for A in range(-3,4):
            for B in range(-3,4):
                for C in range(-3,4):
                    x=parse(f'({A})n+({B})k+({C})')
                    for o,l,c in [(0,0,0),(1,2,-1),(4,0,2)]:
                        if guard2(x,o,l,c):
                            for n in range(o,o+25):
                                for k in range(l,n+c+1):self.assertGreaterEqual(A*n+B*k+C,0)
                        checked+=1
        self.assertEqual(checked,1029)
    def test_rational_normalization(self):
        r=compile_rational('G.f.: 1/(1-x-x^2)',0,[1,1,2,3,5,8]);self.assertEqual(r['q'],[1,-1,-1])
        with self.assertRaises(Reject):compile_rational('G.f.: 1/(1-x-x^2), conjectured',0,[1,1,2,3,5])
    def test_hurwitz(self):
        cases=[('exp(x)',[1]*10),('1/(1-x)',[math.factorial(n) for n in range(10)]),('exp(exp(x)-1)',[1,1,2,5,15,52,203,877,4140,21147]),('sin(x)',[0,1,0,-1,0,1,0,-1,0,1]),('log(1+x)',[0]+[(-1)**(n-1)*math.factorial(n-1) for n in range(1,10)]),('(exp(x)-1)^2/2!',[0,0]+[2**(n-1)-1 for n in range(2,10)])]
        for s,expected in cases:self.assertEqual(compile_egf('E.g.f.: '+s,0,10)['values'],expected,s)
        for s in ['exp(1+x)','sin(1+x)','1/(2-x)','exp(x)/2']:
            with self.assertRaises(Reject):compile_egf('E.g.f.: '+s,0,10)

if __name__=='__main__':unittest.main()
