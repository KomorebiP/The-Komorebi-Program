import pathlib,sys,unittest,math
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parents[1]/'src'))
from quadratic import compile_model,evaluate,Reject
from quadratic import integer_surd_floor,guard
from independent import floor_witness,value
class QuadraticTests(unittest.TestCase):
    def model_values(self,s,o=0,count=20):
        m=compile_model(s,o);return [int(evaluate(m['ast'],n)) for n in range(o,o+count)]
    def test_integer_sqrt_and_exact_squares(self):
        self.assertEqual(self.model_values('a(n)=floor(sqrt(n))'),[math.isqrt(n) for n in range(20)])
        self.assertEqual(self.model_values('a(n)=ceiling(sqrt(n))'),[math.isqrt(n)+(math.isqrt(n)**2!=n) for n in range(20)])
        self.assertEqual(self.model_values('a(n)=floor(sqrt((n-3)^2))'),[abs(n-3) for n in range(20)])
    def test_negative_coefficient_and_denominator(self):
        a=self.model_values('a(n)=floor((-n-3*sqrt(2))/(n+1))');b=self.model_values('a(n)=ceiling((n+3*sqrt(2))/(-n-1))')
        self.assertTrue(all(x<=y<=x+1 for x,y in zip(a,b)))
        self.assertEqual(self.model_values('a(n)=floor((n+sqrt(5))/(-2))'),[-((n+2)//2+1) for n in range(20)])
    def test_nonunit_and_radical_denominators(self):
        self.assertEqual(self.model_values('a(n)=floor(n/sqrt(2))'),[math.isqrt(n*n//2) for n in range(20)])
        self.assertEqual(self.model_values('a(n)=floor(sqrt(n/3))'),[math.isqrt(n//3) for n in range(20)])
    def test_exact_integer_boundary_and_large_power(self):
        self.assertEqual(self.model_values('a(n)=floor(sqrt(4)*n/2)'),list(range(20)))
        self.assertEqual(self.model_values('a(n)=floor(sqrt(10^n))'),[math.isqrt(10**n) for n in range(20)])
        self.assertEqual(self.model_values('a(n)=floor((sqrt(2)*sqrt(2)+n)/3)'),[(n+2)//3 for n in range(20)])
    def test_newton_domain_and_constant_alias(self):
        self.assertEqual(self.model_values('a(n)=floor(sqrt(n*(n-1)))'),[math.isqrt(n*(n-1)) for n in range(20)])
        self.assertEqual(self.model_values('a(n)=floor(n*phi), where phi=(1+sqrt(5))/2'),[0,1,3,4,6,8,9,11,12,14,16,17,19,21,22,24,25,27,29,30])
    def test_outer_integer_closure(self):
        self.assertEqual(self.model_values('a(n)=floor(sqrt(n)+1/2)^2+n'),[(math.isqrt(n)+(n-math.isqrt(n)**2>math.isqrt(n)))**2+n for n in range(20)])
    def test_rejections(self):
        for text in ['a(n)=floor(sqrt(n-1))','a(n)=floor(1/sqrt(n))','a(n)=floor(sqrt(n)+sqrt(2))','a(n)=floor(sqrt(2)^n)','a(n)=floor((1/(n-1))/(1/(n-1))+sqrt(2))','a(n)=floor(sqrt(n)), n>0','a(n)=floor(sqrt(n)) conjecture','a(n)=sqrt(n)','a(n)=floor(sqrt(n))/2','a(n)=floor(sqrt(n)), n=2','a(n)=floor(sqrt(n)), where beta=3']:
            with self.subTest(text=text),self.assertRaises(Reject):compile_model(text,0)
        with self.assertRaises(Reject):compile_model('a(n)=floor(phi(n)+sqrt(2)), where phi=3',0)
        for text in ('a(n)=floor(sqrt((n-100)^2-1))','a(n)=floor(1/(n-100)+sqrt(2))'):
            with self.assertRaises(Reject):compile_model(text,0)
    def test_signed_floor_grid_against_independent_inequalities(self):
        count=0
        for a in range(-17,18):
            for b in range(-9,10):
                for c in range(33):
                    for d in range(1,12):
                        q=integer_surd_floor(a,b,c,d);self.assertTrue(floor_witness(a,b,c,d,q));self.assertFalse(floor_witness(a,b,c,d,q+1));count+=1
        self.assertEqual(count,241395)
    def test_large_near_square_and_independent_rational_boundary(self):
        for bits in (32,128,512,2048):
            for a in (-(1<<bits),1<<bits):
                for b in (-(1<<bits)+1,(1<<bits)-1):
                    for c in ((1<<bits)**2-1,(1<<bits)**2,(1<<bits)**2+1):
                        for d in (2,3,7):self.assertTrue(floor_witness(a,b,c,d,integer_surd_floor(a,b,c,d)))
        m=compile_model('a(n)=floor(n*r)-floor(n*r-3*r)-floor(3*r), where r=(1+sqrt(5))/2',0)
        self.assertEqual(value(m['source_ast'],3),0)
if __name__=='__main__':unittest.main()
