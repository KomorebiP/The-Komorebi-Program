"""Exact retained rational sections; original source indices are preserved. Komorebi P."""
from copy import deepcopy
from math import comb

SOURCE='https://github.com/KomorebiP/The-Komorebi-Program/blob/main/research/sequence-closed-forms/RATIONAL_SECTIONS.md'
PARENTS={'fibonacci':'KSEQ-000025','lucas':'KSEQ-000037','pell':'KSEQ-000038','triangular':'KSEQ-000029','square':'KSEQ-000030','cube':'KSEQ-000031','power-two':'KSEQ-000032','power-three':'KSEQ-000033'}
FIELDS=('section_model_addition','construction_parameters','construction_model','model_source')

def tex_polynomial(label,values):
    terms=[]
    for n,raw in enumerate(values):
        c=int(raw)
        if not c:continue
        term=(str(abs(c)) if n==0 or abs(c)!=1 else '')+('' if n==0 else 'x' if n==1 else 'x^{'+str(n)+'}')
        terms.append(('-' if c<0 else '+' if terms else '')+term)
    terms=terms or ['0'];rows=[label+r'(x)&='+''.join(terms[:2])]
    for at in range(2,len(terms),2):rows.append(r'&\quad '+''.join(terms[at:at+2]))
    return r'\\'.join(rows)

def polynomial(values):
    parts=[]
    for n,raw in enumerate(values):
        c=int(raw)
        if not c:continue
        term=(str(abs(c)) if n==0 else (str(abs(c))+'*' if abs(c)!=1 else '')+('x' if n==1 else 'x^'+str(n)))
        parts.append((' - ' if c<0 and parts else '-' if c<0 else ' + ' if parts else '')+term)
    return ''.join(parts) or '0'

def source_value(kind,m):
    if kind in ('fibonacci','lucas','pell'):
        a,b=(2,1) if kind=='lucas' else (0,1)
        for _ in range(m):a,b=b,(2*b+a if kind=='pell' else a+b)
        return a
    return {'triangular':lambda:m*(m+1)//2,'square':lambda:m*m,'cube':lambda:m**3,'power-two':lambda:2**m,'power-three':lambda:3**m}[kind]()

def model(kind,N,j):
    if kind not in PARENTS or not 2<=N<=12 or not 0<=j<N:raise ValueError('Retained section parameters required')
    if kind in ('fibonacci','lucas','pell'):
        # Trace of [[a,1],[1,0]]^N, evaluated by the trace recurrence.
        a=2 if kind=='pell' else 1;t,u=2,a
        for _ in range(N):t,u=u,a*u+t
        q=[1,-t,(-1)**N]
    elif kind in ('triangular','square','cube'):
        order=4 if kind=='cube' else 3;q=[(-1)**h*comb(order,h) for h in range(order+1)]
    else:q=[1,-(2 if kind=='power-two' else 3)**N]
    order=len(q)-1;seeds=[source_value(kind,N*n+j) for n in range(order)]
    p=[sum(q[h]*seeds[n-h] for h in range(n+1)) for n in range(order)]
    return dict(p=list(map(str,p)),q=list(map(str,q)),homogeneous_start=order,seeds=list(map(str,seeds)))

def enrich(records):
    result=[];count=0
    for original in records:
        if original.get('kind')!='classical multisection' or original.get('source_kind') not in PARENTS:result.append(original);continue
        row=dict(original);assert not any(f in row for f in FIELDS);kind,N,j=row['source_kind'],row['N'],row['j'];m=model(kind,N,j);s=m['homogeneous_start']
        assert row['parent']==PARENTS[kind] and row['offset']==0
        assert row['terms']==[str(source_value(kind,N*n+j)) for n in range(len(row['terms']))]
        row.update(section_model_addition=True,construction_parameters=dict(kind='rational-section',source=kind,stride=N,residue=j),construction_model=m,model_source=SOURCE)
        forms=[dict(id='SFA-16:formula:'+row['id']+':ordinary-gf',title='Ordinary generating function in the local index',kind='generating function',expression='A(x)=P(x)/Q(x); P(x)='+polynomial(m['p'])+'; Q(x)='+polynomial(m['q']),latex=r'\begin{gathered}A(x)=\frac{P(x)}{Q(x)}\\\begin{aligned}'+tex_polynomial('P',m['p'])+r'\\'+tex_polynomial('Q',m['q'])+r'\end{aligned}\end{gathered}',note=f'This sums a(n)x^n with a(n)=b({N}n+{j}). The original root-of-unity formula uses the source degree {N}n+{j}. Original arrays and all initial values are retained in the record download.',source=SOURCE),dict(id='SFA-16:formula:'+row['id']+':constant-recurrence',title='Constant-coefficient recurrence',kind='recurrence',expression=f'a(n)=-sum(h=1..{s}) Q_h*a(n-h), n>={s}',latex=rf'a_n=-\sum_{{h=1}}^{{{s}}}Q_h a_{{n-h}},\quad n\ge {s}',note='Q_0=1. Complete initial values a(0), ..., a('+str(s-1)+'): '+', '.join(m['seeds'])+'. Keep the local origin at zero and source index '+str(N)+'n+'+str(j)+'. The stated order is safe; minimality is not asserted.',source=SOURCE)]
        forms[1]['note']='Q coefficients (ascending): '+', '.join(m['q'])+'. '+forms[1]['note']
        row['formulas']=[*row['formulas'],*forms];result.append(row);count+=1
    assert count==616,count
    return result

def strip_sections(records):
    rows=deepcopy(records)
    for row in rows:
        if not row.get('section_model_addition'):continue
        for field in FIELDS:row.pop(field)
        row['formulas']=[f for f in row['formulas'] if not f.get('id','').startswith('SFA-16:')]
    return rows
