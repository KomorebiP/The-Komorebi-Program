"""Exact structural certificates and adversarial mutations. Komorebi P."""
from copy import deepcopy
from fractions import Fraction as Q
import unittest
from sequence_context_parser import parse_context,evaluate_tree
from sequence_context_models import derive_model,UnsupportedModel
from check_sequence_context_models import verify_model,InvalidCertificate

def coefficients(model,count):
    p=list(map(Q,model['p']));q=list(map(Q,model['q']));out=[]
    for n in range(count):out.append(((p[n] if n<len(p) else 0)-sum(q[k]*out[n-k] for k in range(1,min(n,len(q)-1)+1)))/q[0])
    return out

class ContextModelTests(unittest.TestCase):
    def test_certificate_ids_bind_the_starting_domain(self):
        certificates=[]
        for start in (0,1):
            parsed=parse_context('a(n)=n for n>='+str(start),0)
            certificates.append(verify_model(parsed,derive_model(parsed)))
        self.assertNotEqual(certificates[0]['record_id'],certificates[1]['record_id'])

    def test_structural_models_match_separate_phase_certificates_and_direct_values(self):
        sources=['a(n)=r*(r+1)/2 where r=floor(n/2)','a(n)=floor(n^2/3)+ceiling((n-1)/2) for n>=0','a(n)=n^2+(-2)^n for n>=3','a(n)=r where r=(n+3) mod 4','a(n)=binomial(n+2,3) for n>=0','a(n)=floor(n/2)*(-2)^n for n>=1','a(n)=floor(n/2)^0 for n>=0','a(n)=2^100+n for n>=0','a(n)=binomial(100,50)+n for n>=0','a(n)=n^0 for n>=0','a(n)=r where r=2^(n-n+100)','a(n)=r where r=2^(n-n-2)','a(n)=n-n for n>=0']
        for source in sources:
            parsed=parse_context(source,0);model=derive_model(parsed);cert=verify_model(parsed,model)
            self.assertEqual(cert['status'],'EXACT_FOR_PARSED_EXPRESSION',source)
            start=int(model['first_index']);self.assertEqual(coefficients(model,96),[evaluate_tree(parsed['expanded_ast'],start+n) for n in range(96)],source)

    def test_known_floor_and_tail_models_are_not_full_index_oeis_claims(self):
        parsed=parse_context('a(n)=floor(n/5), n>=2',0);model=derive_model(parsed)
        self.assertEqual(model['first_index'],'2');self.assertEqual(model['period'],5);self.assertEqual(model['q'],['1','0','0','0','0','-2','0','0','0','0','1']);self.assertIn('parsed expression only',model['formal_scope']);self.assertEqual(verify_model(parsed,model)['source_identity'],'CONDITIONAL')

    def test_changed_numerator_denominator_seed_factor_and_domain_reject(self):
        parsed=parse_context('a(n)=r*(r+1)/2 where r=floor(n/2)',0);model=derive_model(parsed)
        mutations=[lambda m:m['p'].__setitem__(0,'1'),lambda m:m['q'].__setitem__(1,'1'),lambda m:m['seeds'].__setitem__(0,'1'),lambda m:m['factors'][0].update(rate='2'),lambda m:m.update(first_index='1'),lambda m:m.update(expanded_ast_sha256='0'*64)]
        for change in mutations:
            wrong=deepcopy(model);change(wrong)
            with self.assertRaises(InvalidCertificate):verify_model(parsed,wrong)

    def test_wrong_period_cannot_hide_a_floor_in_constant_source_samples(self):
        parsed=parse_context('a(n)=floor(n/5), n>=0',0);wrong=derive_model(parsed);wrong.update(period=1,order=2,p=['0'],q=['1','-2','1'],seeds=['0','0'])
        with self.assertRaises(InvalidCertificate):verify_model(parsed,wrong)

    def test_partial_and_non_cfinite_expressions_are_not_guessed_from_a_prefix(self):
        for source in ['a(n)=n^n for n>=1','a(n)=floor(n/101) for n>=0','a(n)=0/(n-1) for n>=2','a(n)=(1/(n-1))^0 for n>=2','a(n)=factorial(n) for n>=0','a(n)=sqrt(n) for n>=0','a(n)=0^n for n>=0','a(n)=2^(n^2) for n>=0']:
            with self.assertRaises(UnsupportedModel):derive_model(parse_context(source,0))

if __name__=='__main__':unittest.main()
