"""Full-index weighted prefix sums of declared recurrence channels. Komorebi P."""
from functools import lru_cache
from sequence_recurrence_channels import channel_catalogue, specifications, direct_values, model, poly, mul

FAMILY_ID='GF-SFA12-PREFIX-SUMS'
SOURCE='https://github.com/KomorebiP/The-Komorebi-Program/blob/main/research/sequence-closed-forms/PREFIX_SUMS.md'
WEIGHTS=(1,1,-1,-1,2,2,1,1,-2,-2,1,1)

def prefix_config(channel,t):return dict(channel,kind='prefix',t=t)

def base_config(c):return {**{k:v for k,v in c.items() if k!='t'},'kind':'recurrence'}

def prefix_values(c,count=24):
    a=direct_values(base_config(c),count);out=[]
    for value in a:out.append(value+c['t']*(out[-1] if out else 0))
    return out

def prefix_model(c):
    m=model(base_config(c));q=mul(list(map(int,m['q'])),[1,-c['t']])
    while len(q)>1 and not q[-1]:q.pop()
    start=2*c['d']+1
    return dict(p=m['p'],q=list(map(str,q)),homogeneous_start=start,seeds=list(map(str,prefix_values(c,start))))

def prefix_forms(c,m,identifier):
    start=2*c['d']+1;t=c['t'];n='All n>=0; integer parameters; b(-1)=0; 0^0=1. The source a is SFA11-RC-'+identifier+' with identical channel parameters. '
    definition='a(k)=sum(i=0..k) binomial(k,i)*(-r)^(k-i)*w_j*q^m*h_j(m), i=d*m+j, 0<=j<d. h_j(0)=alpha_j, h_j(1)=beta_j; h_j(m+2)=u*h_j(m+1)+v*h_j(m). '
    parameters='; '.join(k+'='+str(c[k]) for k in ('d','r','q','u','v','weights','alpha','beta'))+'.'
    rows=[('sum','Weighted partial sum','finite sum',f'b(n)=sum(k=0..n) ({t})^(n-k)*a(k); '+definition,rf'\begin{{gathered}}b_n=\sum_{{k=0}}^n({t})^{{n-k}}a_k,\\a_k=\sum_{{i=0}}^k\binom ki(-r)^{{k-i}}w_jq^m h_j(m),\\i=dm+j,\quad0\le j<d.\end{{gathered}}',n+definition+parameters),
      ('update','Simple update from the source','recurrence',f'b(n)=({t})*b(n-1)+a(n), n>=0; b(-1)=0',rf'b_n='+('' if t==1 else '-' if t==-1 else str(t))+r'b_{n-1}+a_n,\quad b_{-1}=0,\quad n\ge0',n+'Equivalently b(0)=a(0), then b(n)=t*b(n-1)+a(n) for n>=1. The forcing term a is the declared source, not an arbitrary recurrence solution.'),
      ('gf','Rational generating function','generating function','B(x)=P(x)/((1-t*x)Q(x)); t='+str(t)+'; numerator='+poly(m['p'])+'; denominator='+poly(m['q']),r'\begin{gathered}B(x)=\frac{P(x)}{(1-tx)Q(x)},\quad t='+str(t)+r',\\P(x)='+poly(m['p'],True)+r',\\(1-tx)Q(x)='+poly(m['q'],True)+r'.\end{gathered}','A(x)=P(x)/Q(x) is the linked source generating function. Both denominators have constant term 1. The original, possibly unreduced model preserves finite starts.'),
      ('coefficient','Coefficient extraction','coefficient formula',f'b(n)=[x^n] A(x)/(1-({t})*x)',rf'b_n=[x^n]\frac{{A(x)}}{{1-({t})x}}',n),
      ('recurrence','Full-index recurrence with initial values','recurrence',f'b(n)=-sum(ell=1..{start}) R_ell*b(n-ell), n>={start}; R='+str(m['q'])+'; initial values='+str(m['seeds']),rf'b_n=-\sum_{{\ell=1}}^{{{start}}}R_\ell b_{{n-\ell}},\quad n\ge {start}',f'R(x)=(1-t*x)Q(x), ascending coefficients extended by zero, R_0=1. Seeds b(0..{start-1})='+', '.join(m['seeds'])+'. This is a safe recurrence and start, with no minimality claim.')]
    return [dict(id='SFA-12:formula:'+identifier+':'+tag,title=title,kind=kind,expression=plain,latex=tex,note=note,source=SOURCE) for tag,title,kind,plain,tex,note in rows]

@lru_cache(maxsize=1)
def prefix_catalogue():
    from sequence_formula_catalogue import record
    result=[]
    for i,((title,channel),t) in enumerate(zip(specifications(),WEIGHTS),1):
        c=prefix_config(channel,t);m=prefix_model(c);source=f'SFA11-RC-{i:02d}';identifier=f'SFA12-PS-{i:02d}'
        row=record(identifier,f'Weighted partial sums · {title} · t={t}','weighted recurrence-channel partial sum',prefix_values(c),prefix_forms(c,m,f'{i:02d}'),N=1,degree='n',closed_form_collection=True,closed_form_family=FAMILY_ID,prefix_sum_addition=True,construction_parameters=c,construction_model=m,source_example=i)
        row.update(source=SOURCE,source_note='Declared weighted partial sum; SFA-12:T1–T3.',status='Exact authored construction · historical novelty unassessed',explanation='Five representations of the weighted partial sum of the linked source. The source and inverse difference are available together in Connections. No OEIS identity or global distinctness is inferred.')
        examples=[dict(target_index=n,summands=[dict(source_index=k,coefficient=str(t**(n-k))) for k in range(n+1)]) for n in (0,2,4,6)]
        row['library_relations']=[dict(key=f'SFA-12:relation:{i:02d}:prefix',source_id=source,target_id=identifier,operator_type='weighted-prefix',weight=t,title='Weighted partial sum',kind='authored construction',evidence='EXACT',expression=f'b(n)=sum(k=0..n) ({t})^(n-k)*a(k)',latex=rf'b_n=\sum_{{k=0}}^n({t})^{{n-k}}a_k',domain='Over Z; all n>=0; source and target start at zero; 0^0=1.',note='The source is the linked recurrence-channel construction. All of its parameters are retained; t is the displayed partial-sum weight.',proof_url=SOURCE,index_map=dict(source='k',target='n'),examples=examples)]
        result.append(row)
    return result

def attach_prefix_inverses(entries):
    """Add declared inverse edges without mutating the cached predecessor rows."""
    by_id={r['id']:r for r in entries}
    for i,t in enumerate(WEIGHTS,1):
        source=f'SFA12-PS-{i:02d}';target=f'SFA11-RC-{i:02d}'
        examples=[dict(target_index=n,summands=[dict(source_index=n,coefficient='1')]+([dict(source_index=n-1,coefficient=str(-t))] if n else [])) for n in (0,2,4,6)]
        edge=dict(key=f'SFA-12:relation:{i:02d}:difference',source_id=source,target_id=target,operator_type='prefix-difference',weight=t,title='Recover the source by a difference',kind='authored construction',evidence='EXACT',expression=f'b(n)=a(n)-({t})*a(n-1); a(-1)=0',latex=rf'b_n=a_n-({t})a_{{n-1}},\quad a_{{-1}}=0',domain='Over Z; all n>=0; a(-1)=0 is an auxiliary boundary value, not a negative stored index.',note='The input is the partial-sum construction and the output is its original recurrence-channel source. This inverse is a local difference, not the partial-sum operator in reverse.',proof_url=SOURCE,index_map=dict(source='n and n-1; auxiliary a(-1)=0',target='n'),examples=examples)
        by_id[target]['library_relations']=[*by_id[target].get('library_relations',[]),edge]

def prefix_families():
    return [dict(id=FAMILY_ID,title='Weighted partial sums of recurrence channels',engine=None,domain='d>=1; integer channel parameters and t; n>=0; formal series over Z',formula='b(n)=sum(k=0..n)t^(n-k)*a(k); B(x)=A(x)/(1-t*x)',note='t=1 gives ordinary partial sums; t=-1 gives alternating partial sums. The linked source a is an SFA-11 recurrence-channel construction.',paper='SFA-12',locator=1,mode='Authored construction',derivation=SOURCE,family_type='discrete construction',source=SOURCE,paper_title='Weighted partial sums and exact rational simplification',url='generalized-families/'+FAMILY_ID+'.html',kind='generalized family',tags=['generalized','partial sums','recurrence channels','authored constructions'],status='Exact identities · historical novelty unassessed',offset=0,terms=[],formulas=[dict(id='SFA-12:family:'+tag,title=title,kind=kind,expression=expr,latex=tex,note=note,source=SOURCE) for tag,title,kind,expr,tex,note in [
      ('sum','Weighted partial sum','finite sum','b(n)=sum(k=0..n)t^(n-k)*a(k)',r'b_n=\sum_{k=0}^nt^{n-k}a_k','All indices start at zero; 0^0=1.'),
      ('update','Simple update from the source','recurrence','b(n)=t*b(n-1)+a(n), n>=0; b(-1)=0',r'b_n=t b_{n-1}+a_n,\quad b_{-1}=0,\quad n\ge0','Equivalently start with b(0)=a(0), then update from the fixed SFA-11 source for n>=1.'),
      ('gf','Rational generating function','generating function','B(x)=P(x)/((1-t*x)Q(x)); A(x)=P(x)/Q(x)',r'B(x)=\frac{A(x)}{1-tx}=\frac{P(x)}{(1-tx)Q(x)}','P and Q are the source SFA-11 polynomials. Denominators are units at zero.'),
      ('recurrence','Seeded recurrence','recurrence','b(n)=-sum(ell=1..2d+1)R_ell*b(n-ell), n>=2d+1; R=(1-t*x)Q',r'b_n=-\sum_{\ell=1}^{2d+1}R_\ell b_{n-\ell},\quad n\ge2d+1','Use the first 2d+1 defining values. Safe order and start; no minimality claim.'),
      ('inverse','Inverse difference','finite sum','a(n)=b(n)-t*b(n-1), b(-1)=0',r'a_n=b_n-tb_{n-1},\quad b_{-1}=0','This recovers the linked source at every n>=0, including the boundary.')]],recurrence='',explanation='A proved family with twelve explicit constructions and typed forward/inverse relationships in the unified reader.',collection='generalized',paper_refs=[],family_names=['Weighted partial sums of recurrence channels'])]
