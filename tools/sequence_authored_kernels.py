"""Source-bound algebraic-kernel constructions. Author: Komorebi P.

Catalogue membership is not a claim of distinctness or historical novelty.
All stored values are exact integers; the existing authored proofs supply
the all-index identities, independently of the finite verification runs.
"""
from functools import lru_cache

COUNT = 24
FAMILY_ID = 'GF-CF-AUTHORED-KERNELS'
SOURCE = ('https://github.com/KomorebiP/The-Komorebi-Program/blob/main/'
          'research/sequence-closed-forms/AUTHORED_KERNEL_CATALOGUE.md')
EXAMPLES = ('https://github.com/KomorebiP/The-Komorebi-Program/blob/main/'
            'research/sequence-closed-forms/ALGEBRAIC_KERNEL_EXAMPLES.md')

# Six already indexed numerical specializations and the symbolic Example 7
# are intentionally not duplicated. These are source example numbers, not
# counts of pairwise distinct infinite sequences.
KERNELS = {
    3: ('Upper-index binomial coefficients', (1, 3, 3, 1), (1,)),
    4: ('Central trinomial kernel', (1, 1, 1), (1,)),
    5: ('Mixed quadratic and cubic steps', (1, 0, 1, 1), (1,)),
    6: ('Cumulative trinomial kernel', (1, 1, 1), (1, -1)),
}
BLOCKS = {
    12: ('Opposite residue signs', 2, 0, 1, (1, -1), '1'),
    13: ('Geometric dyadic blocks', 2, 0, 2, (1, 1), '1'),
    14: ('Ternary binomial blocks', 3, 0, 1, (1, 1, 1), '1'),
    15: ('Signed ternary blocks', 3, 1, 1, (1, 1, 1), '1'),
    16: ('Three-residue contrast', 3, 2, 1, (1, 0, -1), '1'),
    17: ('Quaternary binomial blocks', 4, 0, 1, (1, 1, 1, 1), '1'),
    18: ('One residue in four', 4, 0, 1, (1, 0, 0, 0), '1'),
    19: ('Geometric five-position blocks', 5, 0, 2, (1, 1, 1, 1, 1), '1'),
    20: ('Weighted ternary residues', 3, 1, 2, (1, 2, 3), '1'),
    21: ('Linear weights on ternary blocks', 3, 0, 1, (1, 1, 1), 'm+1'),
    22: ('Block-index weights', 2, 0, 1, (1, 1), 'm'),
    23: ('Fibonacci-weighted ternary blocks', 3, 0, 1, (1, 1, 1), 'F_m'),
    24: ('Squared block-index weights', 2, 0, 1, (1, 1), 'm^2'),
    25: ('Falling-factorial weights on one residue', 3, 0, 1, (1, 0, 0), 'm(m-1)'),
    26: ('Lucas-weighted dyadic blocks', 2, 0, 1, (1, 1), 'L_m'),
    27: ('Pell-weighted ternary blocks', 3, 0, 1, (1, 1, 1), 'P_m'),
    28: ('Every third block', 2, 0, 1, (1, 1), '1 if m is divisible by 3, else 0'),
    29: ('Two-block finite correction', 3, 1, 1, (1, 1, 1), '1 at m=0, 2 at m=1, 0 otherwise'),
    30: ('Fibonacci and Lucas residue channels', 2, 0, 1, (1, 1), 'F_m on residue 0; L_m on residue 1'),
    31: ('Combined Fibonacci and geometric weights', 3, 1, 1, (1, 1, 1), 'F_m+2^m'),
    32: ('Repeated-root geometric weights', 2, 1, 2, (1, 1), 'm+1'),
}


def _poly(coefficients, variable='t', tex=False):
    terms = []
    for j, c in enumerate(coefficients):
        if not c:
            continue
        power = '' if j == 0 else variable if j == 1 else variable+('^{'+str(j)+'}' if tex else '^'+str(j))
        term = ('' if power and abs(c) == 1 else str(abs(c)))+power
        terms.append((' - ' if c < 0 else ' + ') + term)
    return ''.join(terms).lstrip(' +') if terms else '0'


def _form(title, kind, expression, latex, note):
    return dict(title=title, kind=kind, expression=expression, latex=latex,
                note=note, source=SOURCE)


def _block_forms(number, spec):
    title, d, r, q, weights, weight = spec
    conventions = (f'd={d}, r={r}, q={q}, w={weights}; s_m={weight}. '
                   'Indices n,m start at zero. Use 0^0=1.')
    if number in (23, 30, 31):
        conventions += ' F_0=0,F_1=1,F_(m+2)=F_(m+1)+F_m.'
    if number in (26, 30):
        conventions += ' L_0=2,L_1=1,L_(m+2)=L_(m+1)+L_m.'
    if number == 27:
        conventions += ' P_0=0,P_1=1,P_(m+2)=2P_(m+1)+P_m.'
    mixed = number == 30
    factor = 's_j(m)' if mixed else 'w_j*s_m*q^m'
    factor_tex = r's_j(m)' if mixed else r'w_j s_m q^m'
    finite = _form('Weighted binomial finite sum', 'finite sum',
        f'a(n)=sum(k=0..n) {factor}*binomial(n,m)*(-r)^(n-k); m=floor(k/{d}), j=k-{d}m',
        r'\begin{aligned}a_n&=\sum_{k=0}^{n}'+factor_tex+r'\binom{n}{m}(-r)^{n-k},\\'
        +r'm&=\lfloor k/'+str(d)+r'\rfloor,\quad j=k-'+str(d)+r'm.\end{aligned}', conventions)
    coefficient = _form('Coefficient extraction by block', 'coefficient formula',
        'a(n)=[t^n] (1/(1+r*t))*sum(m=0..n) binomial(n,m)*t^(d*m)*'
        +('sum(j=0..d-1) s_j(m)*t^j' if mixed else 's_m*q^m*W(t); W(t)=sum(j=0..d-1) w_j*t^j'),
        r'\begin{aligned}a_n=[t^n]\frac{1}{1+rt}\sum_{m=0}^{n}\binom{n}{m}t^{'+str(d)+r'm}\\'
        +(r'{}\cdot\sum_{j=0}^{1}s_j(m)t^j.' if mixed else r'{}\cdot s_m q^m W(t).')+r'\end{aligned}', conventions+('' if mixed else ' W(t)='+_poly(weights)+'.'))
    main = 'G(x)=H(q;x) at q='+str(q)
    main_tex = r'G(x)=H('+str(q)+r';x)'
    if number in (21, 32):
        main = f'G(x)=[(1+q*d/dq) H(q;x)] at q={q}'
        main_tex = r'G(x)=\left.(1+q\partial_q)H(q;x)\right|_{q='+str(q)+'}'
    elif number == 22:
        main = 'G(x)=[q*d/dq H(q;x)] at q=1'
        main_tex = r'G(x)=\left.q\partial_q H(q;x)\right|_{q=1}'
    elif number == 24:
        main = 'G(x)=[(q*d/dq)^2 H(q;x)] at q=1'
        main_tex = r'G(x)=\left.(q\partial_q)^2 H(q;x)\right|_{q=1}'
    elif number == 25:
        main = 'G(x)=[q^2*d^2/dq^2 H(q;x)] at q=1'
        main_tex = r'G(x)=\left.q^2\partial_q^2 H(q;x)\right|_{q=1}'
    elif number in (23, 31):
        main = 'G(x)=(H(phi;x)-H(psi;x))/sqrt(5)'+(' + H(2;x)' if number == 31 else '')
        main_tex = r'G(x)=\frac{H(\varphi;x)-H(\psi;x)}{\sqrt5}'+(r'+H(2;x)' if number == 31 else '')
    elif number == 26:
        main = 'G(x)=H(phi;x)+H(psi;x)'
        main_tex = r'G(x)=H(\varphi;x)+H(\psi;x)'
    elif number == 27:
        main = 'G(x)=(H(1+sqrt(2);x)-H(1-sqrt(2);x))/(2sqrt(2))'
        main_tex = r'\begin{aligned}2\sqrt2\,G(x)={}&H(1+\sqrt2;x)\\&-H(1-\sqrt2;x).\end{aligned}'
    elif number == 28:
        main = 'G(x)=(H(1;x)+H(zeta;x)+H(zeta^2;x))/3; zeta=exp(2pi*i/3)'
        main_tex = r'\begin{aligned}3G(x)={}&H(1;x)+H(\zeta;x)\\&+H(\zeta^2;x).\end{aligned}'
    elif number == 29:
        main = 'G(x)=(1+2x+2x^2+7x^3+12x^4+16x^5+8x^6)/(1+x)^2'
        main_tex = r'\begin{aligned}(1+x)^2G(x)={}&1+2x+2x^2+7x^3\\&+12x^4+16x^5+8x^6.\end{aligned}'
    elif number == 30:
        main = 'G(x)=(H_0(phi;x)-H_0(psi;x))/sqrt(5)+H_1(phi;x)+H_1(psi;x); s_0(m)=F_m,s_1(m)=L_m'
        main_tex = r'\begin{aligned}G(x)={}&\frac{H_0(\varphi;x)-H_0(\psi;x)}{\sqrt5}\\&+H_1(\varphi;x)+H_1(\psi;x).\end{aligned}'
    helper = (f'H(q;x)=W(T_q)/((1+{r}*T_q)*(1-{d}*q*x*T_q^({d-1}))); '
              f'T_q=x*(1+q*T_q^{d}), T_q(0)=0; W(t)={_poly(weights)}. ')
    helper_tex = (r'\begin{gathered}H(q;x)=\frac{W(T_q)}{(1+rT_q)(1-'+str(d)+r'qxT_q^{'+str(d-1)+r'})},\\'
                  +r'T_q=x(1+qT_q^{'+str(d)+r'}),\quad T_q(0)=0.\end{gathered}')
    if mixed:
        helper = 'H_j(q;x)=T_q^j/(1-2*q*x*T_q); T_q=x*(1+q*T_q^2), T_q(0)=0; j=0,1. '
        helper_tex = r'\begin{gathered}H_j(q;x)=\frac{T_q^j}{1-2qxT_q},\quad j=0,1,\\T_q=x(1+qT_q^2),\quad T_q(0)=0.\end{gathered}'
    note = conventions+('' if mixed else ' W(t)='+_poly(weights)+'.')+' G(x)=sum(n>=0) a(n)*x^n. '
    if number in (23, 26, 30, 31):
        note += 'phi=(1+sqrt(5))/2 and psi=(1-sqrt(5))/2. '
    if number == 28:
        note += 'zeta is a primitive cube root of unity; its conjugate terms combine exactly. '
    if number in (21, 22, 24, 25, 32):
        note += 'Differentiate in q at fixed x before substituting its stored value. '
    note += 'The displayed auxiliary solution is the unique formal series with constant term zero.'
    gf = _form('Algebraic generating function', 'generating function', main+'; '+helper,
               main_tex if number == 29 else r'\begin{gathered}'+main_tex+r',\\'+helper_tex+r'\end{gathered}', note)
    return [finite, coefficient, gf]


@lru_cache(maxsize=1)
def authored_kernel_catalogue():
    from sequence_algebraic_kernel_examples import example_values
    from sequence_formula_catalogue import record
    values = example_values(COUNT)
    result = []
    for number in sorted(KERNELS.keys() | BLOCKS.keys()):
        if number in KERNELS:
            title, phi, denominator = KERNELS[number]
            p, den = _poly(phi), _poly(denominator)
            pt, dt = _poly(phi, tex=True), _poly(denominator, tex=True)
            note = 'n>=0; T(0)=0 and T=x*Phi(T). Coefficients are formal at the origin. All denominator constants are one.'
            forms = [
                _form('Finite polynomial convolution', 'finite sum',
                      f'a(n)=sum(j=0..n) [t^j]({p})^n * [t^(n-j)]1/({den})',
                      r'a_n=\sum_{j=0}^{n}[t^j]('+pt+r')^n\,[t^{n-j}]\frac{1}{'+dt+'}', note),
                _form('Kernel coefficient formula', 'coefficient formula',
                      f'a(n)=[t^n] ({p})^n/({den})',
                      r'a_n=[t^n]\frac{('+pt+r')^n}{'+dt+'}', note),
                _form('Algebraic generating function', 'generating function',
                      f'G(x)=1/(({_poly(denominator,"T")})*(1-x*Phi\'(T))); Phi(t)={p}; T=x*Phi(T), T(0)=0',
                      r'\begin{gathered}G(x)=\frac{1}{('+_poly(denominator,'T',True)+r')(1-x\Phi^{\prime}(T))},\\'
                      +r'\Phi(t)='+pt+r',\\T=x\Phi(T),\quad T(0)=0.\end{gathered}', note),
            ]
            parameters = dict(phi=list(phi), denominator=list(denominator))
        else:
            title = BLOCKS[number][0];forms = _block_forms(number, BLOCKS[number])
            _, d, r, q, w, weight = BLOCKS[number]
            parameters = dict(d=d, r=r, q=q, weights=list(w), block_weight=weight)
        coefficients = values[number]
        assert len(coefficients) == COUNT and all(v.denominator == 1 if hasattr(v,'denominator') else isinstance(v,int) for v in coefficients)
        item = record(f'KFOR-AK-{number:02d}', title, 'authored algebraic kernel',
                      [int(v) for v in coefficients], forms, N=1, degree='n',
                      closed_form_collection=True, closed_form_family=FAMILY_ID,
                      authored_kernel_addition=True, source_example=number,
                      construction_parameters=parameters)
        item.update(source=SOURCE, source_note='Authored worked construction, Example '+str(number)+'. '+EXAMPLES,
                    status='Exact authored construction · historical novelty unassessed',
                    explanation='The finite sum, coefficient extraction and generating function describe this same fixed construction for every n>=0. The stored 24-term window is finite implementation evidence. No OEIS identity or distinctness claim is inferred.')
        item['tags'] += ['algebraic kernels', 'weighted blocks', 'authored constructions']
        from sequence_authored_residues import additional_forms, declared_relations
        item['formulas'].extend(additional_forms(number))
        from sequence_authored_reading import explicit_forms, reading_relations
        item['formulas'].extend(explicit_forms(number))
        from sequence_authored_shifted import shifted_forms, shifted_relations
        item['formulas'].extend(shifted_forms(number))
        relations=[r for r in declared_relations()+reading_relations()+shifted_relations() if r['target_id']==item['id']]
        if relations:item['library_relations']=relations
        result.append(item)
    assert len(result) == 25
    return result


def authored_kernel_families():
    title = 'Algebraic kernels and weighted binomial blocks'
    formula = 'a_n=[t^n]F(t)*Phi(t)^n; sum(n>=0)a_n*x^n=F(T)/(1-x*Phi\'(T)); T=x*Phi(T), T(0)=0'
    return [dict(id=FAMILY_ID, title=title, engine=None,
        domain='n>=0; Phi polynomial with Phi(0) nonzero; F rational and regular at zero; exact characteristic-zero coefficients',
        formula=formula, note='Twenty-five authored worked constructions, with geometric, polynomial, Fibonacci, Lucas, Pell and periodic block weights. Parameter instances need not be distinct sequences.',
        paper='CLOSED-FORMS-II-III', locator=1, mode='Source-linked construction', derivation=SOURCE,
        family_type='discrete construction', source=SOURCE+'#L1',
        paper_title='Authored algebraic-kernel constructions', url=f'generalized-families/{FAMILY_ID}.html',
        kind='generalized family', tags=['generalized','algebraic kernels','weighted blocks'],
        status='Exact identities · historical novelty unassessed', offset=0, terms=[],
        formulas=[_form('General coefficient transfer', 'generating function', formula,
                       r'\begin{gathered}a_n=[t^n]F(t)\Phi(t)^n,\\G(x)=\frac{F(T)}{1-x\Phi^{\prime}(T)},\\T=x\Phi(T),\quad T(0)=0.\end{gathered}',
                       'Formal-series identity in characteristic zero. Read the source for the weighted-block specializations.')],
        recurrence='', explanation='Local authored proofs, exact integer specializations and independent finite checks. No new OEIS label admission.',
        collection='generalized', paper_refs=[], family_names=[title])]
