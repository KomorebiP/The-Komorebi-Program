"""Closed residue formulas and fixed-construction relations. Komorebi P.

These are identities of declared local definitions over characteristic zero,
not OEIS admissions or universal solution-space transfer certificates.
"""
from math import comb, factorial, prod
from sequence_authored_kernels import BLOCKS

SOURCE = ('https://github.com/KomorebiP/The-Komorebi-Program/blob/main/'
          'research/sequence-closed-forms/AUTHORED_KERNEL_RESIDUES.md')
R0_CASES = tuple(n for n, spec in BLOCKS.items() if spec[2] == 0)
SPECS = {21:((-1,2),(1,2)),22:((-1,2),(0,1)),
         23:((1,1),(0,1)),24:((1,-3,3),(0,1,4)),
         25:((1,-3,3),(0,0,2)),26:((1,1),(2,1)),
         27:((1,2),(0,1)),28:((1,0,0),(1,0,0))}
WEIGHT_TEX = {21:'(m+1)',22:'m',23:'F_m',24:'m^2',25:'m(m-1)',
              26:'L_m',27:'P_m',28:r'\mathbf{1}_{3\mid m}'}


def recurrence_spec(number, j=0):
    if number not in R0_CASES:raise ValueError('Use a declared r=0 construction')
    d=BLOCKS[number][1]
    if type(j) is not int or not 0<=j<d:raise ValueError('Residue outside its block')
    return ((1,1),(0,1) if j==0 else (2,1)) if number==30 else SPECS.get(number,((1,),(1,)))


def residue_recurrence_values(number, count=24):
    """Generate the fixed r=0 case using regular rational residue recurrences."""
    if type(count) is not int or not 1<=count<=256:raise ValueError('Use 1..256 terms')
    if number not in R0_CASES:raise ValueError('Use a declared r=0 construction')
    _,d,_,q,weights,_=BLOCKS[number];channels=[]
    for j in range(d):
        c,seeds=recurrence_spec(number,j);h=len(c)
        # Only the h seed binomials are evaluated, independently by factorials.
        b=[weights[j]*q**i*seeds[i]*factorial(d*i+j)//(factorial(i)*factorial((d-1)*i+j)) for i in range(h)]
        L=lambda m:(m+1)*prod((d-1)*m+j+t for t in range(1,d))
        U=lambda m:prod(d*m+j+t for t in range(1,d+1))
        while len(b)<=max(0,(count-1-j)//d):
            m=len(b)-h;den=prod(L(m+t) for t in range(h))
            value=sum(c[ell]*q**(h-ell)*prod(U(m+t) for t in range(ell,h))*prod(L(m+t) for t in range(ell))*b[m+ell] for ell in range(h))
            value,remainder=divmod(value,den)
            if remainder:raise ArithmeticError('Nonintegral recurrence result')
            b.append(value)
        channels.append(b)
    return [channels[n%d][n//d] for n in range(count)]


def _form(number, tag, title, kind, expression, latex, note):
    return dict(id=f'SFA-02:formula:{number:02d}:{tag}',title=title,kind=kind,
                expression=expression,latex=latex,note=note,source=SOURCE)


def additional_forms(number):
    forms=[]
    if number in R0_CASES:
        _,d,_,q,w,weight=BLOCKS[number]
        factor=(str(q)+r'^m ' if q!=1 else '')+WEIGHT_TEX.get(number,'')
        if w==(1,-1):factor='(-1)^j '+factor
        elif any(v!=1 for v in w):factor='w_j '+factor
        closed=r'a_{'+str(d)+r'm+j}='+factor+r'\binom{'+str(d)+r'm+j}{m}'
        if number==30:closed=r'\begin{aligned}a_{2m}&=F_m\binom{2m}{m},\\a_{2m+1}&=L_m\binom{2m+1}{m}.\end{aligned}'
        note=(f'r=0; m>=0; 0<=j<{d}; n={d}m+j. q={q}, w={w}, s_m={weight}. '
              'Every n>=0 has one such residue decomposition. Fibonacci, Lucas and Pell use the seeds in the defining formula; the indicator is one when its condition holds and zero otherwise.')
        forms.append(_form(number,'closed','Direct residue formula','closed form',
            f'a({d}m+j)=w_j*{q}^m*s_m*binomial({d}m+j,m); '+('s_0(m)=F_m,s_1(m)=L_m' if number==30 else 's_m='+weight),closed,note))
        c,seeds=recurrence_spec(number);h=len(c);terms=[];plain=[]
        for ell in reversed(range(h)):
            coefficient=c[ell]*q**(h-ell)
            if not coefficient:continue
            magnitude=abs(coefficient)
            rhos=''.join(r'R_{m'+('+'+str(t) if t else '')+'}' for t in reversed(range(ell,h)))
            b=r'B_{m'+('+'+str(ell) if ell else '')+'}'
            term=('' if magnitude==1 else str(magnitude))+rhos+b
            sign='-' if coefficient<0 else '+'
            terms.append((sign,term));plain.append((sign,str(magnitude)+'*product(t='+str(ell)+'..'+str(h-1)+')R(m+t)*B(m+'+str(ell)+')'))
        eq=r'\begin{aligned}B_{m+'+str(h)+r'}&='+('−' if terms[0][0]=='-' else '')+terms[0][1]
        for sign,term in terms[1:]:eq+=r'\\&'+sign+term
        eq+=r',\\R_m&=\frac{('+str(d)+r'm+j+1)_{'+str(d)+r'}}{(m+1)('+str(d-1)+r'm+j+1)_{'+str(d-1)+r'}},\\B_m&=a_{'+str(d)+r'm+j}.\end{aligned}'
        recurrence_note=(f'Over Q; fixed residue 0<=j<{d}, m>=0. (u)_k is the finite rising product, with (u)_0=1. '
            f'The displayed recurrence uses h={h}, from c={c}; no minimality is claimed. The h seeds are B_i=a({d}i+j), 0<=i<{h}, available in the exact term window. '
            'All displayed denominator factors are positive integers. No sequence value or residue weight is divided out. This is not a minimal consecutive-index order claim or a modular invertibility claim.')
        forms.append(_form(number,'recurrence','Recurrence on each residue','recurrence',
            f'B(m+{h}) = '+''.join(s+t for s,t in plain).lstrip('+')+f'; B(m)=a({d}m+j); R(m)=({d}m+j+1)_({d})/((m+1)*({d-1}m+j+1)_({d-1}))',eq,recurrence_note))
    extras={
      3:[('binomial','Binomial closed form','closed form','a(n)=binomial(3n,n)',r'a_n=\binom{3n}{n}','n>=0; expand (1+t)^(3n).')],
      4:[('sum','Explicit trinomial sum','finite sum','a(n)=sum(k=0..floor(n/2)) n!/(k!^2*(n-2k)!)',r'a_n=\sum_{k=0}^{\lfloor n/2\rfloor}\frac{n!}{(k!)^2(n-2k)!}','n>=0; ordinary trinomial coefficients.'),
         ('hyper','Terminating hypergeometric form','hypergeometric','a(n)=2F1(-n/2,(1-n)/2;1;4)',r'a_n={}_2F_1\!\left(-\frac n2,\frac{1-n}{2};1;4\right)','n>=0. One upper parameter terminates the series at floor(n/2); (1)_k=k! is nonzero. This is a finite sum, including at argument 4.')],
      5:[('multinomial','Explicit mixed-step sum','finite sum','a(n)=sum(2u+3v=n; u,v>=0) n!/(u!*v!*(n-u-v)!)',r'a_n=\sum_{\substack{2u+3v=n\\u,v\geq0}}\frac{n!}{u!v!(n-u-v)!}','n>=0; the constraint implies u+v<=n, so every factorial is defined.')],
      6:[('central','Central-trinomial relationship','closed form','a(n)=(3^n+T_n)/2; T_n=KFOR-AK-04(n)',r'a_n=\frac{3^n+T_n}{2}','n>=0; T_n is the central trinomial coefficient, the nth term of KFOR-AK-04. Palindromic row coefficients give this full-index identity.'),
         ('gf','Simplified algebraic generating function','generating function','G(x)=(1/(1-3x)+1/sqrt(1-2x-3x^2))/2',r'G(x)=\frac12\left(\frac{1}{1-3x}+\frac{1}{\sqrt{1-2x-3x^2}}\right)','The formal square root has constant term one; the identity includes n=0.')],
      29:[('correction','Closed form with finite corrections','closed form','a(n)=(-1)^n*(1-2n)-[n=1]+4[n=2]+8[n=4]',r'\begin{aligned}a_n={}&(-1)^n(1-2n)\\&-\mathbf1_{n=1}+4\mathbf1_{n=2}+8\mathbf1_{n=4}.\end{aligned}','n>=0. [condition] is one when true and zero otherwise. The finite corrections are required; the alternating linear tail alone starts at n=5.')],
      32:[('closed','Even terms and zero odd terms','closed form','a(2m)=2^m*(m+1)*binomial(2m,m); a(2m+1)=0',r'\begin{aligned}a_{2m}&=2^m(m+1)\binom{2m}{m},\\a_{2m+1}&=0,\qquad m\geq0.\end{aligned}','Every n>=0 is covered, including a(0)=1.'),
          ('gf','Simplified algebraic generating function','generating function','G(x)=(1-4x^2)/(1-8x^2)^(3/2)',r'G(x)=\frac{1-4x^2}{(1-8x^2)^{3/2}}','Use the formal binomial branch with constant term one. This is the r=1,q=2,m+1 block-weight specialization.')],
    }
    forms += [_form(number,*item) for item in extras.get(number,[])]
    return forms


def declared_relations():
    base='KFOR-CF-CB-0';relations=[]
    def add(target,source,title,plain,tex,note,source_map='n',target_map='n'):
        relations.append(dict(key='SFA-02:relation:'+target,source_id=source,target_id=target,
            title=title,kind='authored construction',evidence='EXACT',expression=plain,latex=tex,
            domain='Characteristic zero; fixed library definitions; all local indices start at zero.',
            note=note,proof_url=SOURCE,index_map=dict(source=source_map,target=target_map)))
    add('KFOR-AK-03','KFOR-AK-14','A ternary residue section','b(m)=a(3m), m>=0',r'b_m=a_{3m},\qquad m\geq0','Take residue zero of the ternary block sequence. Sampling does not recover the other residues.','3m','m')
    add('KFOR-AK-06','KFOR-AK-04','Trinomial row symmetry','b(n)=(3^n+a(n))/2, n>=0',r'b_n=\frac{3^n+a_n}{2},\qquad n\geq0','An affine identity of the stated constructions, with explicit inhomogeneous term 3^n.')
    definitions={12:(base,'(-1)^(n mod 2)',r'(-1)^j',2),13:(base,'2^floor(n/2)',r'2^m',2),
       18:('KFOR-AK-17','[n mod 4=0]',r'\mathbf1_{j=0}',4),
       21:('KFOR-AK-14','floor(n/3)+1','(m+1)',3),22:(base,'floor(n/2)','m',2),
       23:('KFOR-AK-14','F_floor(n/3)','F_m',3),24:(base,'floor(n/2)^2','m^2',2),
       25:('KFOR-AK-14','[n mod 3=0]*floor(n/3)*(floor(n/3)-1)',r'\mathbf1_{j=0}m(m-1)',3),
       26:(base,'L_floor(n/2)','L_m',2),27:('KFOR-AK-14','P_floor(n/3)','P_m',3),
       28:(base,'[3 divides floor(n/2)]',r'\mathbf1_{3\mid m}',2)}
    for number,(parent,weight,tex,d) in definitions.items():
        add(f'KFOR-AK-{number:02d}',parent,'Weight or select the source blocks',
            f'b(n)=({weight})*a(n), n>=0',r'\begin{gathered}b_n='+tex+r'a_n,\\n='+str(d)+r'm+j,\quad0\leq j<'+str(d)+r'.\end{gathered}',
            'Here a is the linked source and b the linked target. The weight definitions and seeds are given in the target formulas. Indicators are one when true and zero otherwise. This identity does not assert invertibility.')
    add('KFOR-AK-30',base,'Fibonacci and Lucas residue weights','b(2m)=F_m*a(2m); b(2m+1)=L_m*a(2m+1)',r'\begin{aligned}b_{2m}&=F_m a_{2m},\\b_{2m+1}&=L_m a_{2m+1}.\end{aligned}','m>=0; F_0=0,F_1=1; L_0=2,L_1=1; both satisfy u_(m+2)=u_(m+1)+u_m.')
    add('KFOR-AK-32',base,'Weighted even terms and zero odd terms','b(2m)=2^m*(m+1)*a(2m); b(2m+1)=0',r'\begin{aligned}b_{2m}&=2^m(m+1)a_{2m},\\b_{2m+1}&=0.\end{aligned}','m>=0. This exact fixed-construction identity includes the initial value and all odd zeros.')
    assert len(relations)==15 and len({r['key'] for r in relations})==15
    return relations
