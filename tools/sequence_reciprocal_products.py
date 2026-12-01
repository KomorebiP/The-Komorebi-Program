"""Fixed reciprocal-power EGF products, with both input roles. Komorebi P."""
from math import comb

SOURCE=('https://github.com/KomorebiP/The-Komorebi-Program/blob/main/'
        'research/sequence-closed-forms/RECIPROCAL_PRODUCTS.md')


def product_formula(N, power):
    if type(N) is not int or not 2 <= N <= 16 or type(power) is not int or not 2 <= power <= 8:
        raise ValueError('Use N=2..16 and power=2..8')
    return dict(id=f'SFA-07:formula:{N:02d}:{power:02d}',
        title='Convolution of two reciprocal powers',kind='finite sum',
        expression=f'a(n)=sum(k=0..n) binomial({N}n,{N}k) A_({N},{power-1})(k) A_({N},1)(n-k), n>=0',
        latex=rf'\begin{{gathered}}a_n=\sum_{{k=0}}^n\binom{{{N}n}}{{{N}k}}A^{{({power-1})}}_k A^{{(1)}}_{{n-k}},\\A^{{(s)}}_m=({N}m)![z^{{{N}m}}]D_{{{N}}}(z)^{{-s}}.\end{{gathered}}',
        note=f'D_{N}(z)=sum(m>=0)(-1)^m z^({N}m)/({N}m)!. '
             f'The stored a(n) is A_({N},{power})(n). This is factorial-weighted convolution at compressed index n, not ordinary convolution. '
             'Both input powers use this same denominator. The identity is formal over a characteristic-zero field, with all indices starting at zero; no modular decoding or historical novelty is claimed.',
        source=SOURCE)


def product_relations(entries):
    lookup={}
    for row in entries:
        if row['kind'] in ('reciprocal','reciprocal power'):
            key=(row['N'],row['power'])
            if key in lookup:raise ValueError('Duplicate reciprocal parameter record')
            lookup[key]=row
    if set(lookup)!={(N,r) for N in range(2,17) for r in range(1,9)}:
        raise ValueError('The complete retained reciprocal slice is required')
    result=[]
    for N in range(2,17):
        for r in range(2,9):
            a,b,c=(lookup[(N,p)] for p in (r-1,1,r))
            if any(row['offset']!=0 or len(row['terms'])<24 for row in (a,b,c)):
                raise ValueError('Reciprocal products require the zero-origin stored window')
            examples=[]
            for n in range(8):
                summands=[dict(left_index=k,right_index=n-k,coefficient=str(comb(N*n,N*k))) for k in range(n+1)]
                value=sum(int(t['coefficient'])*int(a['terms'][t['left_index']])*int(b['terms'][t['right_index']]) for t in summands)
                if value!=int(c['terms'][n]):raise ValueError('Reciprocal product example mismatch')
                examples.append(dict(target_index=n,summands=summands))
            result.append(dict(key=f'SFA-07:relation:{N:02d}:{r:02d}',
                input_ids=[a['id'],b['id']],target_id=c['id'],operator_type='egf-convolution',degree_multiplier=N,
                title=f'Multiply reciprocal powers {r-1} and 1 · N={N}',kind='EGF convolution',evidence='EXACT',
                expression=f'c(n)=sum(k=0..n) binomial({N}n,{N}k) a(k)b(n-k), n>=0',
                latex=rf'c_n=\sum_{{k=0}}^n\binom{{{N}n}}{{{N}k}}a_k b_{{n-k}},\quad n\geq0',
                domain=f'The linked fixed constructions over a characteristic-zero field; compressed indices n,k start at zero and the Taylor degree is {N}n.',
                note=f'The input powers are {r-1} and 1; the output power is {r}. Both input roles are required, even when they use the same record. This is a product of their exponential generating functions, not a one-input linear transfer or an inverse rule.',
                index_map=dict(inputs=['k; 0<=k<=n','n-k; 0<=k<=n'],target='n'),proof_url=SOURCE,examples=examples))
    return result


def attach_products(entries):
    by_id={r['id']:r for r in entries}
    for edge in product_relations(entries):
        by_id[edge['target_id']].setdefault('library_relations',[]).append(edge)


def worked_rows(edge,lookup):
    """Check and expand the bounded examples without trusting supplied weights."""
    a,b=(lookup[key] for key in edge['input_ids']);c=lookup[edge['target_id']];N=edge['degree_multiplier']
    rows=[]
    if any(record['offset']!=0 for record in (a,b,c)):raise ValueError('Nonzero product offset')
    for row in edge['examples']:
        n=row['target_index']
        if type(n) is not int or not 0<=n<8 or len(row['summands'])!=n+1:raise ValueError('Invalid product row')
        terms=[]
        for k,term in enumerate(row['summands']):
            if term!=dict(left_index=k,right_index=n-k,coefficient=str(comb(N*n,N*k))):raise ValueError('Invalid product summand')
            terms.append(dict(**term,left_value=a['terms'][k],right_value=b['terms'][n-k]))
        value=sum(int(t['coefficient'])*int(t['left_value'])*int(t['right_value']) for t in terms)
        if str(value)!=c['terms'][n]:raise ValueError('Product target mismatch')
        rows.append(dict(index=n,value=str(value),terms=terms))
    if [r['index'] for r in rows]!=list(range(8)):raise ValueError('Incomplete product examples')
    return rows
