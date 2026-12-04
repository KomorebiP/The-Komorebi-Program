"""Retained rational models of existing k-step declarations. Komorebi P."""
from copy import deepcopy

SOURCE='https://github.com/KomorebiP/The-Komorebi-Program/blob/main/research/sequence-closed-forms/RATIONAL_KSTEP_MODELS.md'
FIELDS=('kstep_model_addition','construction_parameters','construction_model','model_source')

def multiply(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]+=x*y
    return out

def expand(p,q,count):
    assert q[0]==1
    out=[]
    for n in range(count):out.append((p[n] if n<len(p) else 0)-sum(q[j]*out[n-j] for j in range(1,min(n+1,len(q)))))
    return out

def model(k,r,c,standard=False):
    d=[1]+[-c]*k;q=[1]
    for _ in range(r):q=multiply(q,d)
    p=[0]*(k-1)+[1] if standard else [1]
    start=max(len(q)-1,len(p));seeds=expand(p,q,start)
    return dict(p=list(map(str,p)),q=list(map(str,q)),homogeneous_start=start,seeds=list(map(str,seeds)))

def enrich(records):
    result=[]
    for original in records:
        row=dict(original);assert not any(key in row for key in FIELDS)
        k,r,c=row['recurrence_order'],row['power'],row['weight'];standard=row['kind']=='k-bonacci';m=model(k,r,c,standard)
        assert expand(list(map(int,m['p'])),list(map(int,m['q'])),len(row['terms']))==list(map(int,row['terms']))
        row.update(kstep_model_addition=True,construction_parameters=dict(kind='rational-kstep',order=k,power=r,weight=c,seed='standard' if standard else 'tail'),construction_model=m,model_source=SOURCE)
        if r>1:
            start=k*r;formula=dict(id='SFA-15:formula:'+row['id']+':constant-recurrence',title='Constant-coefficient recurrence',kind='recurrence',expression=f'a(n)=-sum(j=1..{start}) q_j*a(n-j), n>={start}; Q(x)=(1-{c}*(x+...+x^{k}))^{r}',latex=rf'a_n=-\sum_{{j=1}}^{{{start}}}q_j a_{{n-j}},\quad n\ge {start}',note=f'Q(x)=(1-{c}(x+...+x^{k}))^{r}=sum(j=0..{start}) q_j*x^j, q_0=1. Use the first {start} values of the defining finite binomial sum as initial values; all {start} seeds and the original P/Q coefficients are retained in the model download. This order is a safe bound, with no minimality claim.',source=SOURCE)
            row['formulas']=[*row['formulas'],formula]
        result.append(row)
    assert len(result)==130
    return result

def strip_models(records):
    """Project to the predecessor, removing later namespaced section additions."""
    from sequence_section_models import strip_sections
    from sequence_classical_sections import strip_classical_sections
    from sequence_reciprocal_windows import strip_reciprocal_windows
    result=strip_sections(strip_classical_sections(strip_reciprocal_windows(records)))
    for row in result:
        if not row.get('kstep_model_addition'):continue
        for field in FIELDS:row.pop(field)
        row['formulas']=[f for f in row['formulas'] if not f.get('id','').startswith('SFA-15:')]
    return result
