"""Alternating declared recurrence sources and their partial sums. Komorebi P."""
from functools import lru_cache
import json
from sequence_recurrence_channels import specifications, direct_values, model, mul, poly
from sequence_prefix_sums import WEIGHTS, prefix_config, prefix_values

FAMILY_ID='GF-SFA14-INTERLEAVED'
SOURCE='https://github.com/KomorebiP/The-Komorebi-Program/blob/main/research/sequence-closed-forms/INTERLEAVED.md'

def interleave_config(c,t):return {**c,'kind':'interleave','t':t}

def channel_config(c):return {k:('recurrence' if k=='kind' else v) for k,v in c.items() if k!='t'}

def interleave_values(c,count=24):
    base=channel_config(c);a=direct_values(base,(count+1)//2);b=prefix_values(prefix_config(base,c['t']),(count+1)//2)
    return [(a if n%2==0 else b)[n//2] for n in range(count)]

def dilate(p):
    out=[0]*(2*len(p)-1)
    for j,v in enumerate(p):out[2*j]=int(v)
    return out

def interleave_model(c):
    m=model(channel_config(c));p=mul(dilate(m['p']),[1,1,-c['t']]);q=mul(dilate(m['q']),[1,0,-c['t']])
    for v in (p,q):
        while len(v)>1 and not v[-1]:v.pop()
    start=4*c['d']+2
    return dict(p=list(map(str,p)),q=list(map(str,q)),homogeneous_start=start,seeds=list(map(str,interleave_values(c,start))))

def forms(c,m,suffix):
    note='All local indices start at zero. a is SFA11-RC-'+suffix+'; b is SFA12-PS-'+suffix+'. Use 0^0=1.'
    parameters=' Retained parameters: '+ '; '.join(k+'='+str(c[k]) for k in ('d','r','q','u','v','weights','alpha','beta','t'))+'.'
    start=m['homogeneous_start'];t=c['t']
    rows=[
      ('parity','Alternating source values','coefficient formula','c(2n)=a(n); c(2n+1)=b(n); b(n)=sum(k=0..n) t^(n-k)*a(k)',r'\begin{gathered}c_{2n}=a_n,\quad c_{2n+1}=b_n,\\b_n=\sum_{k=0}^n t^{n-k}a_k,\quad n\ge0.\end{gathered}',note+parameters),
      ('gf','Rational generating function','generating function','C(x)=A(x^2)+x*B(x^2)=P(x^2)*(1+x-t*x^2)/((1-t*x^2)*Q(x^2)); t='+str(t)+'; numerator='+poly(m['p'])+'; denominator='+poly(m['q']),r'\begin{gathered}C(x)=A(x^2)+x B(x^2),\\C(x)=\frac{P(x^2)(1+x-tx^2)}{(1-tx^2)Q(x^2)},\\t='+str(t)+r'.\end{gathered}',note+' A=P/Q is the original recurrence source; B=A/(1-tx). The original unreduced integer P/Q arrays are retained.'),
      ('coefficient','Coefficient extraction','coefficient formula','c(n)=[x^n] (A(x^2)+x*B(x^2))',r'c_n=[x^n]\bigl(A(x^2)+x B(x^2)\bigr)',note+' A=P/Q is the linked recurrence source, and B=A/(1-t*x). Original expanded polynomials are retained in the generating-function expression and record JSON.'),
      ('recurrence','Full-index recurrence with initial values','recurrence','c(n)=-sum(j=1..'+str(start)+') D_j*c(n-j), n>='+str(start)+'; D='+str(m['q'])+'; seeds='+str(m['seeds']),r'c_n=-\sum_{j=1}^{'+str(start)+r'}D_j c_{n-j},\quad n\ge '+str(start),note+' D=(1-t*x^2)Q(x^2), D_0=1; ascending coefficients are extended by zero. Seeds c(0..'+str(start-1)+')='+', '.join(m['seeds'])+'. This is a safe order and start, with no minimality claim.'),
      ('sections','Recover both source sequences','index relation','a(n)=c(2n); b(n)=c(2n+1)',r'a_n=c_{2n},\qquad b_n=c_{2n+1},\qquad n\ge0',note+' These are even and odd coefficient sections, not multiplication by a fixed series on every possible input.')]
    return [dict(id='SFA-14:formula:'+suffix+':'+tag,title=title,kind=kind,expression=plain,latex=tex,note=n,source=SOURCE) for tag,title,kind,plain,tex,n in rows]

@lru_cache(maxsize=1)
def interleave_catalogue():
    from sequence_formula_catalogue import record
    out=[]
    for i,((title,base),t) in enumerate(zip(specifications(),WEIGHTS),1):
        suffix=f'{i:02d}';c=interleave_config(base,t);m=interleave_model(c);identifier='SFA14-IL-'+suffix;a='SFA11-RC-'+suffix;b='SFA12-PS-'+suffix
        row=record(identifier,'Alternating source and partial sums · '+title,'interleaved recurrence and partial sums',interleave_values(c),forms(c,m,suffix),N=1,degree='n',closed_form_collection=True,closed_form_family=FAMILY_ID,interleave_addition=True,construction_parameters=c,construction_model=m,source_example=i)
        row.update(source=SOURCE,source_note='Declared parity construction; SFA-14:T1–T3.',status='Exact authored construction · historical novelty unassessed',explanation='Five representations of the alternating recurrence source and weighted partial sum. Both inputs and both coefficient sections are linked in Connections. No external sequence identity is inferred.')
        row['library_relations']=[dict(key='SFA-14:relation:'+suffix+':interleave',input_ids=[a,b],target_id=identifier,operator_type='interleave',title='Alternate the two source sequences',kind='authored construction',evidence='EXACT',expression='c(2n)=a(n); c(2n+1)=b(n)',latex=r'c_{2n}=a_n,\quad c_{2n+1}=b_n,\quad n\ge0',domain='Over Z; both source origins and the target origin are zero; all n>=0.',note='a is the recurrence source and b its weighted partial sum. The inputs are ordered: even positions use a, odd positions use b.',proof_url=SOURCE,index_map=dict(inputs=['n at output 2n','n at output 2n+1'],target='2n and 2n+1'),examples=[dict(target_index=n,input_slot=n%2,source_index=n//2) for n in (0,1,4,5,8,9)])]
        out.append(row)
    return out

def attach_interleave_sections(entries):
    by_id={r['id']:r for r in entries}
    for i in range(1,13):
        suffix=f'{i:02d}';source='SFA14-IL-'+suffix
        for residue,target in [(0,'SFA11-RC-'+suffix),(1,'SFA12-PS-'+suffix)]:
            edge=dict(key=f'SFA-14:relation:{suffix}:section-{residue}',source_id=source,target_id=target,operator_type='parity-section',residue=residue,title='Recover the '+('even' if residue==0 else 'odd')+' source',kind='authored construction',evidence='EXACT',expression=f'b(n)=a(2n+{residue})',latex=rf'b_n=a_{{2n+{residue}}},\quad n\ge0',domain='Over Z; all n>=0; both local origins are zero.',note='The input a is the interleaved construction; b is its '+('even' if residue==0 else 'odd')+' source. This changes the source index by the displayed map.',proof_url=SOURCE,index_map=dict(source=f'2n+{residue}',target='n'),examples=[dict(target_index=n,source_index=2*n+residue) for n in (0,1,3,5)])
            by_id[target]['library_relations']=[*by_id[target].get('library_relations',[]),edge]

def interleave_families():
    return [dict(id=FAMILY_ID,title='Alternating recurrence sources and partial sums',engine=None,domain='d>=1; integer channel parameters and t; all local indices start at zero',formula='c(2n)=a(n); c(2n+1)=b(n); b(n)=sum(k=0..n)t^(n-k)*a(k)',note='The recurrence source a is the SFA-11 construction with the displayed parameters; b is its SFA-12 weighted partial sum.',paper='SFA-14',locator=1,mode='Authored construction',derivation=SOURCE,family_type='discrete construction',source=SOURCE,paper_title='Interleaving declared rational sources',url='generalized-families/'+FAMILY_ID+'.html',kind='generalized family',tags=['generalized','interleaving','coefficient sections','recurrence channels','partial sums'],status='Exact identities · historical novelty unassessed',offset=0,terms=[],formulas=[dict(id='SFA-14:family:'+tag,title=title,kind=kind,expression=expr,latex=tex,note=note,source=SOURCE) for tag,title,kind,expr,tex,note in [
      ('parity','Alternating source values','coefficient formula','c(2n)=a(n); c(2n+1)=b(n)',r'c_{2n}=a_n,\quad c_{2n+1}=b_n','a is the recurrence source; b is its weighted partial sum. All n>=0.'),
      ('gf','Rational generating function','generating function','C(x)=P(x^2)*(1+x-t*x^2)/((1-t*x^2)*Q(x^2))',r'C(x)=\frac{P(x^2)(1+x-tx^2)}{(1-tx^2)Q(x^2)}','A=P/Q is the declared SFA-11 source, and B=A/(1-tx).'),
      ('coefficient','Coefficient extraction','coefficient formula','c(n)=[x^n] (A(x^2)+x*B(x^2))',r'c_n=[x^n](A(x^2)+x B(x^2))','Local coefficient index n>=0.'),
      ('recurrence','Seeded recurrence','recurrence','c(n)=-sum(j=1..4d+2)D_j*c(n-j), n>=4d+2',r'c_n=-\sum_{j=1}^{4d+2}D_j c_{n-j},\quad n\ge4d+2','D=(1-t*x^2)Q(x^2), D_0=1; retain the first 4d+2 defining values. Safe bound, not minimality.'),
      ('sections','Recover both source sequences','index relation','a(n)=c(2n); b(n)=c(2n+1)',r'a_n=c_{2n},\quad b_n=c_{2n+1}','The parity sections recover both fixed inputs at every local index.')]],recurrence='',explanation='A proved family with twelve fixed constructions and typed two-input and coefficient-section relationships in the unified reader.',collection='generalized',paper_refs=[],family_names=['Alternating recurrence sources and partial sums'])]
