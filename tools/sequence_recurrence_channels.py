"""Authored full-index recurrence channels and their binomial transforms. Komorebi P."""
from functools import lru_cache
from math import comb

FAMILY_ID='GF-SFA11-RECURRENCE-CHANNELS'
SOURCE='https://github.com/KomorebiP/The-Komorebi-Program/blob/main/research/sequence-closed-forms/RECURRENCE_CHANNELS.md'
CASES=[
 ('Jacobsthal-type dyadic channels',2,1,1,2,(1,1),(0,1),(1,1),1),
 ('Pell-type ternary channels',3,1,2,1,(1,1,-1),(0,2,1),(1,2,3),-1),
 ('Signed periodic quaternary channels',4,2,1,-1,(1,-1,2,1),(1,0,2,-1),(0,1,1,2),2),
 ('Repeated-root affine channels',3,-2,2,-1,(1,2,-1),(1,0,2),(3,1,1),1),
 ('Asymmetric recurrence channels',2,-1,3,2,(2,-1),(1,-2),(2,3),-2),
 ('Finite-memory channels',4,3,0,0,(1,-1,2,1),(1,2,0,-1),(2,1,3,1),2),
]
def config(d,r,q,u,v,weights,alpha,beta):
 return dict(kind='recurrence',d=d,r=r,q=q,u=u,v=v,weights=list(weights),alpha=list(alpha),beta=list(beta))
def specifications():
 result=[]
 for title,d,q,u,v,w,a,b,r in CASES:
  result.extend([(title+' · unshifted',config(d,0,q,u,v,w,a,b)),(title+' · shift r='+str(r),config(d,r,q,u,v,w,a,b))])
 return result
def direct_values(c,count=24):
 d=c['d'];channels=[]
 for j in range(d):
  h=[c['alpha'][j],c['beta'][j]]
  for _ in range(2,(count-1)//d+1):h.append(c['u']*h[-1]+c['v']*h[-2])
  channels.append(h)
 return [sum(comb(n,k)*(-c['r'])**(n-k)*c['weights'][k%d]*c['q']**(k//d)*channels[k%d][k//d] for k in range(n+1)) for n in range(count)]
def add(a,b):
 result=[0]*max(len(a),len(b))
 for p in (a,b):
  for i,x in enumerate(p):result[i]+=x
 return result
def scale(a,c):return [c*x for x in a]
def mul(a,b):
 result=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):result[i+j]+=x*y
 return result
def power(a,n):
 result=[1]
 for _ in range(n):result=mul(result,a)
 return result
def model(c):
 d=c['d'];s=[1,c['r']];sd=power(s,d);q=add(add(power(s,2*d),[0]*d+scale(sd,-c['u']*c['q'])),[0]*(2*d)+[-c['v']*c['q']**2]);p=[0]
 for j in range(d):p=add(p,[0]*j+scale(mul(power(s,d-j-1),add(scale(sd,c['alpha'][j]),[0]*d+[(c['beta'][j]-c['u']*c['alpha'][j])*c['q']])),c['weights'][j]))
 while len(p)>1 and p[-1]==0:p.pop()
 while len(q)>1 and q[-1]==0:q.pop()
 assert q[0]==1 and len(p)<=2*d and len(q)<=2*d+1
 return dict(p=list(map(str,p)),q=list(map(str,q)),homogeneous_start=2*d,seeds=list(map(str,direct_values(c,2*d))))
def poly(coeff,tex=False):
 result=[]
 for i,raw in enumerate(coeff):
  n=int(raw)
  if not n:continue
  sign='-' if n<0 else '+';m=abs(n);term=('' if i and m==1 else str(m))+('' if i==0 else 'x' if i==1 else 'x^{'+str(i)+'}' if tex else 'x^'+str(i));result.append((sign,term))
 if not result:return '0'
 return ('-' if result[0][0]=='-' else '')+result[0][1]+''.join(' '+s+' '+t for s,t in result[1:])
def forms(c,m,identifier):
 d=c['d'];note='Over Z; n>=0; 0^0=1. h_j(0)=alpha_j, h_j(1)=beta_j, h_j(m+2)=u h_j(m+1)+v h_j(m). '+ '; '.join(k+'='+str(c[k]) for k in ['d','r','q','u','v','weights','alpha','beta'])+'.'
 rows=[('sum','Binomial sum across recurrence channels','finite sum','a(n)=sum(k=0..n) binomial(n,k)*(-r)^(n-k)*w_j*q^m*h_j(m); k=d*m+j, 0<=j<d',r'\begin{gathered}a_n=\sum_{k=0}^{n}\binom nk(-r)^{n-k}w_jq^m h_j(m),\\k=dm+j,\quad0\le j<d.\end{gathered}',note),
 ('channels','Interleaved channel coefficients','coefficient formula','c(d*m+j)=w_j*q^m*h_j(m); a(n)=sum(k=0..n) binomial(n,k)*(-r)^(n-k)*c(k)',r'\begin{gathered}c_{dm+j}=w_jq^m h_j(m),\\a_n=\sum_{k=0}^{n}\binom nk(-r)^{n-k}c_k.\end{gathered}',note),
 ('gf','Rational generating function','generating function','A(x)=P(x)/Q(x); P(x)='+poly(m['p'])+'; Q(x)='+poly(m['q']),r'\begin{gathered}A(x)=\frac{P(x)}{Q(x)},\\P(x)='+poly(m['p'],True)+r',\\Q(x)='+poly(m['q'],True)+r'.\end{gathered}','A(x)=sum(n>=0)a(n)x^n in Z[[x]]. Q(0)=1. This presentation retains finite starts; no cancellation or minimality claim is made.'),
 ('recurrence','Full-index recurrence with initial values','recurrence','sum(ell=0..'+str(2*d)+') Q_ell*a(n-ell)=0 for n>='+str(2*d)+'; Q='+str(m['q'])+'; initial values='+str(m['seeds']),r'\sum_{\ell=0}^{'+str(2*d)+r'}Q_\ell a_{n-\ell}=0,\qquad n\ge '+str(2*d),r'Coefficients are ascending in the displayed Q, extended by zero. Q_0=1. Initial a(0..'+str(2*d-1)+')='+', '.join(m['seeds'])+'. The recurrence determines this fixed construction, not a minimal order.')]
 return [dict(id='SFA-11:formula:'+identifier+':'+tag,title=title,kind=kind,expression=plain,latex=tex,note=explanation,source=SOURCE) for tag,title,kind,plain,tex,explanation in rows]
@lru_cache(maxsize=1)
def channel_catalogue():
 from sequence_formula_catalogue import record
 result=[];specs=specifications()
 for i,(title,c) in enumerate(specs,1):
  m=model(c);row=record(f'SFA11-RC-{i:02d}',title,'recurrence-channel binomial transform',direct_values(c),forms(c,m,f'{i:02d}'),N=1,degree='n',closed_form_collection=True,closed_form_family=FAMILY_ID,recurrence_channel_addition=True,construction_parameters=c,construction_model=m,source_example=i)
  row.update(source=SOURCE,source_note='Declared recurrence-channel construction, SFA-11:T1–T3.',status='Exact authored construction · historical novelty unassessed',explanation='Four full-index representations of the same declared construction. Initial values are finite implementation evidence; the source gives the general proofs. No OEIS identification or global distinctness claim is inferred.')
  source_number=i+1 if i%2 else i-1;other=specs[source_number-1][1];delta=other['r']-c['r'];examples=[]
  for n in (0,2,4,6):examples.append(dict(target_index=n,summands=[dict(source_index=k,coefficient=str(comb(n,k)*delta**(n-k))) for k in range(n+1)]))
  row['library_relations']=[dict(key=f'SFA-11:relation:{source_number:02d}-to-{i:02d}',source_id=f'SFA11-RC-{source_number:02d}',target_id=row['id'],operator_type='binomial-transform',shift=delta,title='Binomial connection between shifts',kind='authored construction',evidence='EXACT',expression=f'b(n)=sum(k=0..n) binomial(n,k)*({delta})^(n-k)*a(k)',latex=r'b_n=\sum_{k=0}^{n}\binom nk('+str(delta)+r')^{n-k}a_k',domain='Over Z; all n>=0; actual indices start at zero; 0^0=1.',note='The linked constructions share the same recurrence channels and differ only in r. The inverse uses the opposite shift. This is a full-index identity of the declared definitions.',proof_url=SOURCE+'#sfa-11t3--connections-between-shifts',index_map=dict(source='k',target='n'),examples=examples)]
  result.append(row)
 assert len(result)==12
 return result
def channel_families():
 result=[dict(id=FAMILY_ID,title='Binomial transforms of recurrence channels',engine=None,domain='d>=1; integer parameters; n>=0; recurrence channels start at zero; formal series over Z',formula='a_n=sum(k=0..n) binomial(n,k)(-r)^(n-k) w_j q^m h_j(m), k=dm+j',note='Independent channel seeds with a common second-order recurrence. The exact tool accepts d=1..8 and integer parameters -12..12.',paper='SFA-11',locator=1,mode='Authored construction',derivation=SOURCE,family_type='discrete construction',source=SOURCE,paper_title='Binomial transforms of recurrence channels',url='generalized-families/'+FAMILY_ID+'.html',kind='generalized family',tags=['generalized','recurrence channels','binomial transforms','authored constructions'],status='Exact identities · historical novelty unassessed',offset=0,terms=[],formulas=[dict(id='SFA-11:family:sum',title='Recurrence-channel transform',kind='finite sum',expression='a(n)=sum(k=0..n) binomial(n,k)*(-r)^(n-k)*w_j*q^m*h_j(m), k=d*m+j',latex=r'\begin{gathered}a_n=\sum_{k=0}^{n}\binom nk(-r)^{n-k}w_jq^m h_j(m),\\k=dm+j,\quad0\le j<d.\end{gathered}',note='h_j(0)=alpha_j; h_j(1)=beta_j; h_j(m+2)=u*h_j(m+1)+v*h_j(m). See source for rational generating function and recurrence.',source=SOURCE)],recurrence='',explanation='A proved family with twelve explicit constructions and fixed-object shift connections. No OEIS admission or historical novelty claim.',collection='generalized',paper_refs=[],family_names=['Binomial transforms of recurrence channels'])]

 result[0]['formulas'] += [
  dict(id='SFA-11:family:gf',title='Rational generating function',kind='generating function',expression='A(x)=P(x)/Q(x); s=1+r*x; Q=s^(2d)-u*q*x^d*s^d-v*q^2*x^(2d); P=sum(j=0..d-1)w_j*x^j*s^(d-j-1)*(alpha_j*s^d+(beta_j-u*alpha_j)*q*x^d)',latex=r'\begin{gathered}A(x)=P(x)/Q(x),\quad s=1+rx,\\Q(x)=s^{2d}-uqx^ds^d-vq^2x^{2d},\\P(x)=\sum_{j=0}^{d-1}w_jx^js^{d-j-1}\bigl(\alpha_js^d+(\beta_j-u\alpha_j)qx^d\bigr).\end{gathered}',note='Over Z[[x]] for integer parameters; Q(0)=1. No analytic convergence assumption.',source=SOURCE),
  dict(id='SFA-11:family:recurrence',title='Full-index recurrence',kind='recurrence',expression='a(n)=-sum(ell=1..2d)Q_ell*a(n-ell), n>=2d; first2d values from the defining sum',latex=r'a_n=-\sum_{\ell=1}^{2d}Q_\ell a_{n-\ell},\quad n\ge2d',note='Q coefficients are ascending and extended by zero. The order/start2d is a safe bound, not a minimal-order claim.',source=SOURCE),
  dict(id='SFA-11:family:shift',title='Connection between shift parameters',kind='finite sum',expression='a(n;r2)=sum(k=0..n)binomial(n,k)*(r1-r2)^(n-k)*a(k;r1)',latex=r'a_n(r_2)=\sum_{k=0}^{n}\binom nk(r_1-r_2)^{n-k}a_k(r_1)',note='All other channel parameters are fixed. This identity includes n=0 and is inverted by reversing r1,r2.',source=SOURCE)]
 return result
