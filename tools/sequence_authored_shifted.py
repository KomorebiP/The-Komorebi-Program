"""Explicit fixed cubic and shifted-block representations. Komorebi P."""
from math import comb
SOURCE=('https://github.com/KomorebiP/The-Komorebi-Program/blob/main/'
        'research/sequence-closed-forms/AUTHORED_SHIFTED_CONSTRUCTIONS.md')
DOMAIN='Formal ordinary generating series over a field of characteristic zero; indices start at zero. No analytic convergence, minimal-order, OEIS admission or modular uniqueness claim.'

def _form(n,tag,title,kind,plain,tex,note):
 return dict(id=f'SFA-06:formula:{n:02d}:{tag}',title=title,kind=kind,expression=plain,latex=tex,note=DOMAIN+' '+note,source=SOURCE)

def shifted_forms(n):
 forms=[]
 def add(*args):forms.append(_form(n,*args))
 if n==5:
  add('cubic','Cubic equation for the generating function','generating function',
      '(31x^3+18x^2-x-4)G(x)^3+(x+3)G(x)+1=0; G(0)=1',
      r'\begin{gathered}K(x)G(x)^3+(x+3)G(x)+1=0,\\K(x)=31x^3+18x^2-x-4,\\G(0)=1.\end{gathered}',
      'The constant-one formal branch is unique: the derivative in G at (0,1) is -9. This is the retained coefficient construction with Phi(t)=1+t^2+t^3.')
  add('ode','Differential equation for the generating function','differential equation',
      'P(x)G\'\'(x)+Q(x)G\'(x)+R(x)G(x)=0; P=x(9x+1)(31x^3+18x^2-x-4); Q=1116x^4+560x^3+54x^2+16x-2; R=558x^3+174x^2+24x',
      r'\begin{gathered}P G^{\prime\prime}+QG^{\prime}+RG=0,\\P=x(9x+1)K,\\K=31x^3+18x^2-x-4,\\\begin{aligned}Q={}&1116x^4+560x^3\\&+54x^2+16x-2,\end{aligned}\\R=558x^3+174x^2+24x.\end{gathered}',
      'An exact polynomial divisibility certificate proves the equation on the retained formal branch. P vanishes at the origin; coefficient extraction, not ordinary-point uniqueness, supplies the recurrence.')
  add('recurrence','Regular recurrence for the cubic-step construction','recurrence',
      '2(n+1)(2n+1)a(n+1)=n(53-37n)a(n)+(9n^2+27n-12)a(n-1)+(193n^2-405n+212)a(n-2)+279(n-1)(n-2)a(n-3); n>=3; (a0,a1,a2,a3)=(1,0,2,3)',
      r'\begin{gathered}2(n+1)(2n+1)a_{n+1}\\=\begin{aligned}[t]&n(53-37n)a_n\\&+(9n^2+27n-12)a_{n-1}\\&+(193n^2-405n+212)a_{n-2}\\&+279(n-1)(n-2)a_{n-3},\end{aligned}\\n\geq3,\\(a_0,a_1,a_2,a_3)=(1,0,2,3).\end{gathered}',
      'The leading coefficient is nonzero at every stated index. All four seeds are displayed. The recurrence follows by coefficient comparison in the certified differential equation.')
 if n in (15,16,20,31):
  if n==15:
   plain='a(n)=sum(m=0..M-1) binomial(n,m)(-1)^(n-3m-2)+e_s*binomial(n,M); e=(1,0,1)'
   tex=r'a_n=\sum_{m=0}^{M-1}\binom nm(-1)^{n-3m-2}+e_s\binom nM'
  elif n==16:
   plain='a(n)=3sum(m=0..M-1) binomial(n,m)(-2)^(n-3m-2)+h_s*binomial(n,M); h=(1,-2,3)'
   tex=r'a_n=3\sum_{m=0}^{M-1}\binom nm(-2)^{n-3m-2}+h_s\binom nM'
  elif n==20:
   plain='a(n)=2sum(m=0..M-1) 2^m*binomial(n,m)(-1)^(n-3m-2)+2^M*h_s*binomial(n,M); h=(1,1,2)'
   tex=r'\begin{aligned}a_n={}&2\sum_{m=0}^{M-1}2^m\binom nm(-1)^{n-3m-2}\\&+2^M h_s\binom nM.\end{aligned}'
  else:
   plain='a(n)=sum(m=0..M-1) (F_m+2^m)*binomial(n,m)(-1)^(n-3m-2)+(F_M+2^M)e_s*binomial(n,M); e=(1,0,1)'
   tex=r'\begin{aligned}a_n={}&\sum_{m=0}^{M-1}(F_m+2^m)\binom nm(-1)^{n-3m-2}\\&+(F_M+2^M)e_s\binom nM.\end{aligned}'
  tail={15:r'e=(1,0,1)',16:r'h=(1,-2,3)',20:r'h=(1,1,2)',31:r'e=(1,0,1)'}[n]
  add('blocks','Sum over complete blocks and the last residue','finite sum',plain+'; n=3M+s, 0<=s<3, M>=0',r'\begin{gathered}'+tex+r',\\n=3M+s,\quad0\leq s<3,\quad '+tail+r'.\end{gathered}',
      'An empty sum is zero, including M=0. Every exponent in the complete-block sum is nonnegative. '+('F_0=0, F_1=1, F_(m+2)=F_(m+1)+F_m.' if n==31 else 'The nonzero shift r is retained; this is not the r=0 residue formula.'))
 if n in (15,16,20):
  values={15:('(27x^4-4x)G^2(G-1)+(3x^2+2x+1)G-(4x^2+2x+1)=0',r'\begin{aligned}0={}&(27x^4-4x)G^2(G-1)\\&+(3x^2+2x+1)G-(4x^2+2x+1).\end{aligned}',1),
    16:('xK((7x+4)G^3-3G^2)+(9x^3-15x^2+4x+1)G+2x-1=0; K=27x^3-4',r'\begin{gathered}\begin{aligned}0={}&xK\big((7x+4)G^3-3G^2\big)\\&+(9x^3-15x^2+4x+1)G+2x-1,\end{aligned}\\K=27x^3-4.\end{gathered}',1),
    20:('4xK((x-1)G^3+2G^2)+(90x^3-12x^2-5x-9)G+51x^2+22x+9=0; K=27x^3-2',r'\begin{gathered}\begin{aligned}0={}&4xK\big((x-1)G^3+2G^2\big)\\&+(90x^3-12x^2-5x-9)G\\&+51x^2+22x+9,\end{aligned}\\K=27x^3-2.\end{gathered}',-9)}
  plain,tex,derivative=values[n]
  add('cubic','Cubic equation for the generating function','generating function',plain+'; G(0)=1',tex,
      f'G means G(x), with G(0)=1. The polynomial derivative in G at (0,1) is {derivative}, so this constant-one formal branch is unique. An exact elimination certificate binds it to the retained auxiliary-series definition.')
 if n==32:
  add('radical','Explicit square-root generating function','generating function','G(x)=(1-4x^2)/(1-8x^2)^(3/2)',r'G(x)=\frac{1-4x^2}{(1-8x^2)^{3/2}}',
      'The square root has constant term one. At r=1 the unweighted dyadic expression cancels to (1-4qx^2)^(-1/2); apply 1+q partial_q before setting q=2.')
  add('recurrence','Two-step recurrence with both parity seeds','recurrence','(n+2)^2*a(n+2)=8(n+4)(n+1)*a(n); n>=0; a(0)=1,a(1)=0',r'\begin{gathered}(n+2)^2a_{n+2}=8(n+4)(n+1)a_n,\\n\geq0,\quad a_0=1,\quad a_1=0.\end{gathered}',
      'The leading coefficient is nonzero for n>=0. The zero odd channel is retained; no division by a sequence value is used.')
 return forms

def shifted_recurrence_values(number,count=128):
 if type(count) is not int or not 1<=count<=128 or number not in (5,32):raise ValueError('Use construction5 or32 and1..128 terms')
 a=[1,0,2,3] if number==5 else [1,0]
 while len(a)<count:
  if number==5:
   n=len(a)-1;num=n*(53-37*n)*a[n]+(9*n*n+27*n-12)*a[n-1]+(193*n*n-405*n+212)*a[n-2]+279*(n-1)*(n-2)*a[n-3];den=2*(n+1)*(2*n+1)
  else:n=len(a)-2;num=8*(n+4)*(n+1)*a[n];den=(n+2)**2
  v,r=divmod(num,den)
  if r:raise ArithmeticError('Nonintegral fixed-construction recurrence')
  a.append(v)
 return a[:count]

def _series(count,d):
 # Coefficients of T=x(1+T^d), via exact Lagrange coefficients.
 values=[]
 for n in range(count):
  if n==0 or (n-1)%d:values.append(0);continue
  value,remainder=divmod(comb(n,(n-1)//d),n);assert not remainder;values.append(value)
 return values

def complete_block_values(number,count=128):
 if number not in (15,16,20,31) or type(count) is not int or not 1<=count<=128:raise ValueError('Use construction15,16,20 or31 and1..128 terms')
 r,q,c,h={15:(1,1,1,(1,0,1)),16:(2,1,3,(1,-2,3)),20:(1,2,2,(1,1,2)),31:(1,1,1,(1,0,1))}[number]
 fib=[0,1]
 for m in range(count):fib.append(fib[-1]+fib[-2])
 weight=lambda m:fib[m]+2**m if number==31 else 1
 out=[]
 for n in range(count):
  M,s=divmod(n,3);out.append(c*sum(weight(m)*q**m*comb(n,m)*(-r)**(n-3*m-2) for m in range(M))+weight(M)*q**M*h[s]*comb(n,M))
 return out
def _mul(a,b):return [sum(a[k]*b[n-k] for k in range(n+1)) for n in range(len(a))]
def _inverse(a):
 assert a[0]==1;v=[1]
 for n in range(1,len(a)):v.append(-sum(a[k]*v[n-k] for k in range(1,n+1)))
 return v
def shifted_relations():
 rows=[]
 for tag,source,target,title,plain,tex,d,note in [
  ('restore-ternary','15','14','Restore the unshifted ternary construction','B(x)=(1+T)A(x); T=x(1+T^3), T(0)=0',r'\begin{gathered}B(x)=(1+T)A(x),\\T=x(1+T^3),\quad T(0)=0.\end{gathered}',3,'For n>=0, b(n)=a(n)+sum(3m+1<=n) binomial(3m,m)/(2m+1)*a(n-3m-1). A and B are the source and target ordinary generating functions.'),
  ('contrast-ternary','14','16','Change the ternary shift and residue weights','(1+2T)(1+T+T^2)B(x)=(1-T^2)A(x); T=x(1+T^3), T(0)=0',r'\begin{gathered}(1+2T)(1+T+T^2)B(x)\\=(1-T^2)A(x),\\T=x(1+T^3),\quad T(0)=0.\end{gathered}',3,'Multiply the source generating function by (1-T^2)/((1+2T)(1+T+T^2)). The two denominator factors are units at the origin.'),
  ('fill-four-residues','18','17','Fill the four fixed residue channels','B(x)=(1+T+T^2+T^3)A(x); T=x(1+T^4), T(0)=0',r'\begin{gathered}B(x)=(1+T+T^2+T^3)A(x),\\T=x(1+T^4),\quad T(0)=0.\end{gathered}',4,'This reconstructs the stated fixed unweighted block construction. It is not an inverse to masking an arbitrary sequence.')]:
  count=8;t=_series(count,d);one=[1]+[0]*(count-1);t2=_mul(t,t)
  if tag=='restore-ternary':kernel=[a+b for a,b in zip(one,t)]
  elif tag=='contrast-ternary':kernel=_mul([a-b for a,b in zip(one,t2)],_inverse(_mul([a+2*b for a,b in zip(one,t)],[a+b+c for a,b,c in zip(one,t,t2)])))
  else:kernel=[a+b+c+e for a,b,c,e in zip(one,t,t2,_mul(t2,t))]
  examples=[dict(target_index=n,summands=[dict(source_index=n-k,coefficient=str(c)) for k,c in enumerate(kernel[:n+1]) if c]) for n in range(count)]
  rows.append(dict(key='SFA-06:relation:'+tag,source_id='KFOR-AK-'+source,target_id='KFOR-AK-'+target,title=title,kind='authored construction',evidence='EXACT',expression=plain,latex=tex,domain=DOMAIN,note=note+' Fixed-object identity; no universal solution-space transfer or modular decoding is asserted.',proof_url=SOURCE,index_map=dict(source='0..n, by the displayed generating-function convolution',target='n>=0'),examples=examples))
 return rows
