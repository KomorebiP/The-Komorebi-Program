"""Source-bound constructors for retained classical sections. Komorebi P."""
from copy import deepcopy
from math import comb, factorial

SOURCE='https://github.com/KomorebiP/The-Komorebi-Program/blob/main/research/sequence-closed-forms/CLASSICAL_SECTIONS.md'
PARENTS={'catalan':'KSEQ-000034','central-binomial':'KSEQ-000035','factorial':'KSEQ-000024','bell':'KSEQ-000022','fubini':'KSEQ-000023'}
FIELDS=('section_constructor_addition','construction_parameters','section_constructor','constructor_source')

def source_values(kind,count):
    if kind=='factorial':return [factorial(m) for m in range(count)]
    if kind in ('catalan','central-binomial'):return [comb(2*m,m)//(m+1 if kind=='catalan' else 1) for m in range(count)]
    if kind not in ('bell','fubini'):raise ValueError('Unknown classical parent')
    row=[1];values=[];weights=[factorial(k) if kind=='fubini' else 1 for k in range(count)]
    for m in range(count):
        values.append(sum(v*weights[k] for k,v in enumerate(row)))
        row=[0]+[(k+1)*(row[k+1] if k+1<len(row) else 0)+row[k] for k in range(m+1)]
    return values

def definition(kind,j):
    result=dict(type='factorial-product' if kind=='factorial' else 'factorial-ratio' if kind in ('catalan','central-binomial') else 'stirling-sum',seed=str(source_values(kind,j+1)[j]))
    if kind in ('bell','fubini'):result['weights']='factorial' if kind=='fubini' else 'one'
    return result

def formula(kind,N,j):
    m=f'{N}n+{j}';seed=definition(kind,j)['seed']
    if kind in ('bell','fubini'):
        weight='k! ' if kind=='fubini' else '';texweight=r'k!\,' if kind=='fubini' else ''
        return dict(id=f'SFA-19:formula:{kind}:{N}:{j}:stirling',title='Finite Stirling sum at the source index',kind='finite sum',expression=f'a(n)=sum(k=0..{m}) {weight}S({m},k)',latex=rf'a_n=\sum_{{k=0}}^{{{m}}}{texweight}\left\{{\!\begin{{matrix}}{m}\\k\end{{matrix}}\!\right\}}',note=f'Second-kind Stirling numbers: S(0,0)=1, zero outside 0<=k<=m, S(m+1,k)=k S(m,k)+S(m,k-1). Local n>=0; original source index m={m}. Exact declared construction, without a rational P/Q claim.',source=SOURCE)
    denominator='1' if kind=='factorial' else 'prod(h=1..'+str(N)+') '+('((m+h)*(m+h+1))' if kind=='catalan' else '(m+h)^2')
    numerator='prod(h=1..'+str(N if kind=='factorial' else 2*N)+') '+('(m+h)' if kind=='factorial' else '(2m+h)')
    dt='1' if kind=='factorial' else rf'\prod_{{h=1}}^{{{N}}}'+(r'\bigl[(m+h)(m+h+1)\bigr]' if kind=='catalan' else '(m+h)^2')
    ut=rf'\prod_{{h=1}}^{{{N if kind=="factorial" else 2*N}}}'+('(m+h)' if kind=='factorial' else '(2m+h)')
    return dict(id=f'SFA-19:formula:{kind}:{N}:{j}:recurrence',title='Exact recurrence in the local index',kind='recurrence',expression=f'D(m) a(n+1)=U(m) a(n); m={m}; a(0)={seed}; D(m)={denominator}; U(m)={numerator}',latex=rf'\begin{{gathered}}D(m)a_{{n+1}}=U(m)a_n,\quad m={m},\\a_0={seed},\quad n\ge0,\\D(m)={dt},\\U(m)={ut}.\end{{gathered}}',note='All denominator factors are positive for m>=0. This recurrence and its stated initial value determine every term. Coefficients depend on the local index; no constant-coefficient or rational P/Q model is asserted.',source=SOURCE)

def enrich(records):
    result=[];count=0;cached={kind:source_values(kind,288) for kind in PARENTS}
    for original in records:
        kind=original.get('source_kind')
        if original.get('kind')!='classical multisection' or kind not in PARENTS:result.append(original);continue
        row=dict(original);N,j=row['N'],row['j']
        assert 2<=N<=12 and 0<=j<N and row['parent']==PARENTS[kind] and row['offset']==0 and not any(k in row for k in FIELDS)
        assert row['terms']==[str(cached[kind][N*n+j]) for n in range(24)]
        row.update(section_constructor_addition=True,construction_parameters=dict(kind='classical-section',source=kind,stride=N,residue=j),section_constructor=definition(kind,j),constructor_source=SOURCE)
        row['formulas']=[*row['formulas'],formula(kind,N,j)];result.append(row);count+=1
    assert count==385,count
    return result

def strip_classical_sections(records):
    rows=deepcopy(records)
    for row in rows:
        if not row.get('section_constructor_addition'):continue
        for key in FIELDS:row.pop(key)
        row['formulas']=[f for f in row['formulas'] if not f.get('id','').startswith('SFA-19:')]
    return rows
