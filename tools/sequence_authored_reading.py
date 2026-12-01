"""Explicit authored representations and fixed-record connections. Komorebi P."""
SOURCE=('https://github.com/KomorebiP/The-Komorebi-Program/blob/main/'
        'research/sequence-closed-forms/AUTHORED_KERNEL_READING.md')

def _form(number,tag,title,kind,plain,tex,note):
    return dict(id=f'SFA-05:formula:{number:02d}:{tag}',title=title,kind=kind,
                expression=plain,latex=tex,note=note,source=SOURCE)

def explicit_forms(number):
    branch='Formal series over a field of characteristic zero; the square root has constant term one. Every denominator displayed here is a unit at the origin. No analytic convergence or modular uniqueness claim.'
    forms={
      3:[('recurrence','First-order recurrence','recurrence',
          '2(n+1)(2n+1)a(n+1)=3(3n+1)(3n+2)a(n); a(0)=1',
          r'\begin{gathered}2(n+1)(2n+1)a_{n+1}\\=3(3n+1)(3n+2)a_n,\quad a_0=1.\end{gathered}',
          'n>=0, over Q. The leading coefficient is nonzero at every stated index. This specifies the fixed binomial construction; no order-minimality claim.'),
         ('hyper-gf','Hypergeometric generating function','generating function',
          'G(x)=2F1(1/3,2/3;1/2;27x/4)',
          r'G(x)={}_2F_1\!\left(\frac13,\frac23;\frac12;\frac{27x}{4}\right)',
          'G(x)=sum(n>=0)a(n)x^n, interpreted formally. The coefficient is (27/4)^n(1/3)_n(2/3)_n/((1/2)_n n!). All rising-product denominator factors are nonzero in characteristic zero; analytic convergence is not asserted.')],
      4:[('radical','Square-root generating function','generating function',
          'G(x)=1/sqrt(1-2x-3x^2)',r'G(x)=\frac{1}{\sqrt{1-2x-3x^2}}',branch),
         ('recurrence','Three-term recurrence','recurrence',
          '(n+1)a(n+1)=(2n+1)a(n)+3n*a(n-1); a(0)=a(1)=1',
          r'\begin{gathered}(n+1)a_{n+1}=(2n+1)a_n+3n a_{n-1},\\n\geq1,\quad a_0=a_1=1.\end{gathered}',
          'Over Q; n>=1 with both initial values shown. It follows by differentiating the formal generating function. The leading coefficient never vanishes in this index range; no minimality is claimed.')],
      6:[('forced','Recurrence with a geometric forcing term','recurrence',
          '(n+1)a(n+1)=(2n+1)a(n)+3n*a(n-1)+3^n; a(0)=1,a(1)=2',
          r'\begin{aligned}(n+1)a_{n+1}={}&(2n+1)a_n+3n a_{n-1}\\&+3^n,\quad n\geq1;\\a_0={}&1,\quad a_1=2.\end{aligned}',
          'Over Q. Uses the proved identity 2a(n)=3^n+T_n with T_n from KFOR-AK-04. The forcing term is part of the full-index formula.'),
         ('homogeneous','Consecutive-index homogeneous recurrence','recurrence',
          '(n+3)a(n+3)=(5n+11)a(n+2)-3(n+1)a(n+1)-9(n+1)a(n); a(0)=1,a(1)=2,a(2)=6',
          r'\begin{aligned}(n+3)a_{n+3}={}&(5n+11)a_{n+2}\\&-3(n+1)a_{n+1}-9(n+1)a_n,\\&n\geq0;\quad(a_0,a_1,a_2)=(1,2,6).\end{aligned}',
          'Over Q; n>=0. Subtract three times one forced equation from the next. All three seeds are required. No minimal-order or modular decoding claim.')],
      12:[('radical','Square-root generating function','generating function',
           'G(x)=(1+D-2x)/((1+D)D); D=sqrt(1-4x^2)',
           r'\begin{gathered}G(x)=\frac{1+\Delta-2x}{(1+\Delta)\Delta},\\\Delta=\sqrt{1-4x^2}.\end{gathered}',branch)],
      13:[('radical','Square-root generating function','generating function',
           'G(x)=(1+D+2x)/((1+D)D); D=sqrt(1-8x^2)',
           r'\begin{gathered}G(x)=\frac{1+\Delta+2x}{(1+\Delta)\Delta},\\\Delta=\sqrt{1-8x^2}.\end{gathered}',branch)],
      22:[('radical','Square-root generating function','generating function',
           'G(x)=2x^2/D^3*(1+2x*(1+2D)/(1+D)^2); D=sqrt(1-4x^2)',
           r'\begin{gathered}G(x)=\frac{2x^2}{\Delta^3}\left(1+\frac{2x(1+2\Delta)}{(1+\Delta)^2}\right),\\\Delta=\sqrt{1-4x^2}.\end{gathered}',branch+' This is the block weight m, including its zero initial values.')],
      24:[('radical','Square-root generating function','generating function',
           'G(x)=(2x^2/D^3+12x^4/D^5)*(1+2x*(1+2D)/(1+D)^2)+16x^5/(D^3*(1+D)^3); D=sqrt(1-4x^2)',
           r'\begin{aligned}G(x)={}&\left(\frac{2x^2}{\Delta^3}+\frac{12x^4}{\Delta^5}\right)\\&\cdot\left(1+\frac{2x(1+2\Delta)}{(1+\Delta)^2}\right)\\&+\frac{16x^5}{\Delta^3(1+\Delta)^3},\\\Delta={}&\sqrt{1-4x^2}.\end{aligned}',branch+' This is the block weight m^2, including its zero initial values.')]
    }
    return [_form(number,*item) for item in forms.get(number,[])]

def recurrence_values(number,count=128):
    """Exact regular recurrences for three fixed constructions, not discovery."""
    if type(count) is not int or not 1<=count<=128:raise ValueError('Use 1..128 terms')
    if number not in (3,4,6):raise ValueError('Use construction 3, 4 or 6')
    values=[1] if number==3 else [1,1] if number==4 else [1,2]
    while len(values)<count:
        n=len(values)-1
        numerator=3*(3*n+1)*(3*n+2)*values[n] if number==3 else (2*n+1)*values[n]+3*n*values[n-1]+(3**n if number==6 else 0)
        denominator=2*(n+1)*(2*n+1) if number==3 else n+1
        value,remainder=divmod(numerator,denominator)
        if remainder:raise ArithmeticError('Nonintegral fixed-construction recurrence')
        values.append(value)
    return values[:count]

def reading_relations():
    rows=[]
    def add(tag,source,target,title,plain,tex,maps,note):
        rows.append(dict(key='SFA-05:relation:'+tag,source_id='KFOR-AK-'+source,target_id='KFOR-AK-'+target,
            title=title,kind='authored construction',evidence='EXACT',expression=plain,latex=tex,
            domain='Characteristic zero; the linked fixed constructions; m>=0.',note=note,
            proof_url=SOURCE,index_map=dict(source=maps[0],target=maps[1])))
    add('linear-to-square','22','24','Multiply the block-index weight',
        'b(n)=floor(n/2)*a(n), n>=0',r'b_n=\lfloor n/2\rfloor a_n,\qquad n\geq0',('n','n'),
        'The common dyadic binomial factor is retained. This includes the zero initial values and does not assert invertibility.')
    add('geometric-two-to-five','13','19','The same geometric weight across two block sizes',
        'binomial(2m+i,m)*b(5m+j)=binomial(5m+j,m)*a(2m+i); 0<=i<2,0<=j<5',
        r'\begin{gathered}\binom{2m+i}{m}b_{5m+j}\\=\binom{5m+j}{m}a_{2m+i},\\0\leq i<2,\quad0\leq j<5.\end{gathered}',('2m+i; 0<=i<2','5m+j; 0<=j<5'),
        'Both normalized residue values equal 2^m. The cross-multiplied identity divides by no sequence value. It is not a universal transfer certificate or a claim about modular invertibility.')
    add('ternary-to-quaternary','14','17','Unweighted residues across block sizes',
        'binomial(3m+i,m)*b(4m+j)=binomial(4m+j,m)*a(3m+i); 0<=i<3,0<=j<4',
        r'\begin{gathered}\binom{3m+i}{m}b_{4m+j}\\=\binom{4m+j}{m}a_{3m+i},\\0\leq i<3,\quad0\leq j<4.\end{gathered}',('3m+i; 0<=i<3','4m+j; 0<=j<4'),
        'Both normalized residue values equal one. All binomial factors are positive integers. No modular decoding or sequence distinctness is inferred.')
    add('fibonacci-even-channel','23','30','Fibonacci weights in the even channel',
        'binomial(3m,m)*b(2m)=binomial(2m,m)*a(3m)',
        r'\binom{3m}{m}b_{2m}=\binom{2m}{m}a_{3m}',('3m','2m'),
        'Only the target even channel is specified. Both sides equal F_m times the two binomial factors, including F_0=0. No value of F_m is divided out.')
    add('lucas-odd-channel','26','30','Lucas weights in the odd channel',
        'b(2m+1)=a(2m+1)',r'b_{2m+1}=a_{2m+1}',('2m+1','2m+1'),
        'Only the target odd channel is specified. Together with its separate Fibonacci even-channel relation this describes both target channels. It does not identify the whole two records.')
    return rows
