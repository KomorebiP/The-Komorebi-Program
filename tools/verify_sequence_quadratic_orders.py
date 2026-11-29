"""Finite implementation checks for the quadratic-order rule; no fitted recurrences."""
import argparse,hashlib,itertools,json,time
from fractions import Fraction as F
from math import comb
from pathlib import Path
from sequence_quadratic_orders import classify,terms,mul,gamma

def direct_determinant(a,b,c,n):
    matrix=[[F(0) if (i+j)%2 else (a+b*((i+j)//2)+c*((i+j)//2)*((i+j)//2-1))*comb(i+j,(i+j)//2) for j in range(n)] for i in range(n)]
    value=F(1)
    for k in range(n):
        row=next((i for i in range(k,n) if matrix[i][k]),None)
        if row is None:return F(0)
        if row!=k:matrix[k],matrix[row]=matrix[row],matrix[k];value=-value
        pivot=matrix[k][k];value*=pivot
        for i in range(k+1,n):
            ratio=matrix[i][k]/pivot
            for j in range(k+1,n):matrix[i][j]-=ratio*matrix[k][j]
            matrix[i][k]=F(0)
    return value

def boundary_order(b,c):
    if not b:return 7 if c else 0
    if not c:return 3
    return 15 if 3*c==2*b else 21

def verify(output,audit_sympy=False):
    started=time.monotonic()
    grid=[(0,b,c) for b,c in itertools.product(range(-3,4),repeat=2)]
    grid += [(a,b,c) for a in [-1,1,2] for b,c in itertools.product([-1,0,1,2],repeat=2)]
    cases=[];full_checks=recurrence_checks=sympy_checks=0
    if audit_sympy:
        import sympy as sp
        x=sp.Symbol('x')
    for a,b,c in grid:
        result=classify(a,b,c);values=terms(a,b,c,80)
        assert result['recurrence_starts_at']==1
        if not a:assert result['order']==boundary_order(b,c),(a,b,c,result['order'])
        if not c:
            known=0 if a==b==0 else 3 if a==0 else 1 if b==0 else 7 if b==2*a else 9
            assert result['order']==known,(a,b,c,result['order'])
        assert mul(result['numerator'],result['common_factor'])==result['uncancelled_numerator']
        assert mul(result['denominator'],result['common_factor'])==result['uncancelled_denominator']
        for n in range(11):
            assert direct_determinant(F(a),F(b),F(c),n)==values[n]
            full_checks+=1
        recurrence=list(reversed(result['denominator']));degree=result['order']
        for n in range(1,len(values)-degree):
            assert sum(coef*values[n+i] for i,coef in enumerate(recurrence))==0,(a,b,c,n)
            recurrence_checks+=1
        if audit_sympy:
            # Direct high-degree gcd, separate from the seven small-divisor gcds.
            hp=sp.Poly.from_list(list(reversed(result['uncancelled_numerator'])),x,domain=sp.ZZ)
            dp=sp.Poly.from_list(list(reversed(result['uncancelled_denominator'])),x,domain=sp.ZZ)
            gp=sp.gcd(hp,dp);normalized=sp.Poly(gp.as_expr()/gp.eval(0),x,domain=sp.QQ)
            got=[F(int(v.p),int(v.q)) for v in reversed(normalized.all_coeffs())]
            assert got==result['common_factor'],(a,b,c)
            # Independently spell out Theorem K's polynomial.
            aa=4*a*a;pp=-8*a+8*b-24*c;qq=24*a*a-32*a*b-96*a*c+16*b*b
            expression=(x-2*a)*(x**4+pp*x**3+qq*x*x+aa*pp*x+aa*aa)*(x**4+4*(b-2*a)*x**3+(24*a*a-16*a*b+48*a*c)*x*x+16*a*a*(b-2*a)*x+16*a**4)
            assert list(reversed(sp.Poly(expression,x).all_coeffs()))==gamma(a,b,c)
            sympy_checks+=1
        cases.append({'parameters':[a,b,c],'order':degree,'numerator_degree':len(result['numerator'])-1,
          'denominator_degree':degree,'cancelled_degree':len(result['common_factor'])-1,
          'terms_0_through_79_sha256':hashlib.sha256(json.dumps(values).encode()).hexdigest()})
    rational_cases=[('0','3/2','1'),('0','-1/3','0'),('0','0','-2/7'),('1/2','1/3','1/5')]
    for triple in rational_cases:
        result=classify(*triple);a,b,c=map(F,triple);scale=result['integer_scale']
        integer_terms=terms(*result['integer_parameters'],11)
        for n in range(11):
            assert direct_determinant(a,b,c,n)==F(integer_terms[n],scale**n)
            full_checks+=1
        rec=[F(v) for v in result['recurrence_ascending']]
        expected=[F(v,scale**(result['order']-i)) for i,v in enumerate(reversed(result['denominator']))]
        assert rec==expected
        if not a:assert result['order']==boundary_order(b,c)
    result={'status':'passed','integer_cases':len(grid),'rational_cases':len(rational_cases),
      'a_zero_grid_cases':49,'direct_full_matrix_checks':full_checks,
      'defining_terms_per_integer_case':80,'recurrence_residuals_checked':recurrence_checks,
      'independent_sympy_gcd_checks':sympy_checks,'cases':cases,
      'seconds':time.monotonic()-started,
      'scope':'Finite implementation and sample checks. Universal conclusions require Theorem K and the written generating-function and confluence proofs.'}
    output.parent.mkdir(parents=True,exist_ok=True);output.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8',newline='\n')
    print(json.dumps({k:v for k,v in result.items() if k!='cases'}))

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--output',type=Path,required=True);parser.add_argument('--audit-sympy',action='store_true')
    args=parser.parse_args();verify(args.output,args.audit_sympy)
