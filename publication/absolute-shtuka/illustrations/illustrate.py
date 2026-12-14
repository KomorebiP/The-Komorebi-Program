"""Komorebi P. Twelve illustrated readings of Toward an Absolute Shtuka.
All marks, paths, labels, equations and construction lines are drawn as vectors.
"""
import os, sys, json, hashlib, math, re, io, itertools, collections
from math import pi, sin, cos, sqrt, log, exp, asinh, cosh, atan2, hypot
from pathlib import Path
import pymupdf as fitz
from reportlab.pdfgen import canvas
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.colors import HexColor as color
import matplotlib as mpl
from matplotlib.mathtext import MathTextParser
from matplotlib.font_manager import FontProperties

ROOT=Path(__file__).resolve().parent
BASE=ROOT.parent/'paper'/'build'/'Collected.pdf'
OUT=ROOT/'build'
OUT.mkdir(exist_ok=True)
TITLE='Toward an Absolute Shtuka'
AUTHOR='Komorebi P.'
W,H=612,792
L,R=48,564
fontdir=Path(os.environ.get('KOMOREBI_FONTS','C:/Windows/Fonts'))
for name,file in [('body','georgia'),('bold','georgiab'),('ital','georgiai'),('ui','segoeui'),
                  ('sb','seguisb'),('heavy','segoeuib'),('mono','consola'),('symbol','seguisym')]:
    fm.registerFont(TTFont(name,str(fontdir/(file+'.ttf'))))
mpl.rcParams['mathtext.fontset']='stix'
parser=MathTextParser('path')
ink='#142F39';teal='#00695F';copper='#A34525';light='#E5F3F0';clay='#F9EBE0'
sea='#45978D'; blue='#335C85'; slate='#506670'; linen='#F5F4EF'; gold='#D9A16B'
muted='#81989B';white='#FFFFFF'; grey='#F0F4F4';grid='#C4D5D4';fig='#F9FBFA'
nav='#0E464A'
COVER='A visual guide'
pages=[
 ('Three marks, one height','Arithmetic contact','Example 1.2',8),
 ('Why the order of the letters matters','Alternating flags','Section 2',10),
 ('A loop with a nonzero return','Divided transport','Section 2.1',11),
 ('Where the factorial comes from','Integral descent','Theorem 6.8',32),
 ('Ten pairs make a polynomial','Gaussian coefficients','Supplement 153, Proposition 2.1',193),
 ('Changing the marked chart','Mixed transport','Supplement 154, Theorem 6.2',213),
 ('Two orientations, one real length','The normal line','Supplement 154, Theorem 5.1',211),
 ('Equal determinants, different lattices','Integral comparison','Supplement 154, Proposition 16.2',230),
 ('Which factors have a partner?','Reduction modulo two','Supplement 155, Theorem 5.1',238),
 ('Two zeros reverse the sign','The dihedral cover','Supplement 155, Lemma 13.1',250),
 ('Which coefficients are fixed?','Frobenius solutions','Supplement 155, Lemma 17.1',260),
 ('What the certificates establish','Comparison modulo four','Supplement 155, Corollary 17.3',261)]
# Source pages and optional extra return points are indexed in the original volume.
boundaries={1:0,4:0,5:0,6:0,7:0,35:2,123:4,196:5,211:7,212:6,226:8,236:7,239:9,248:10,251:10,126:4,258:11,255:12,262:12}
boundaries.update({p[3]:i for i,p in enumerate(pages,1)})
evidence=json.loads((ROOT.parent/'checks/155/finite.json').read_text('utf8'))
cert=evidence['level128']+evidence['level256']
MANIFEST=[]
flags=[]
mathfonts=set()

def pdf():
    return canvas.Canvas(io.BytesIO(),pagesize=(W,H),invariant=1,pageCompression=1)
def fill(c):cv.setFillColor(color(c))
def rect(x,y,w,h,c,stroke=None,lw=.7):
    if c:fill(c)
    if stroke:cv.setStrokeColor(color(stroke));cv.setLineWidth(lw)
    cv.rect(x,H-y-h,w,h,stroke=int(bool(stroke)),fill=int(bool(c)))
def poly(a,c=None,st=ink,lw=.9,close=True):
    path=cv.beginPath();path.moveTo(a[0][0],H-a[0][1])
    for x,y in a[1:]:path.lineTo(x,H-y)
    if close:path.close()
    if c:fill(c)
    if st:cv.setStrokeColor(color(st));cv.setLineWidth(lw)
    cv.drawPath(path,stroke=int(bool(st)),fill=int(bool(c)))
def line(x,y,u,v,c=grid,lw=.75,dash=None):
    if dash:cv.setDash(dash)
    poly([(x,y),(u,v)],None,c,lw,False)
    if dash:cv.setDash()
def rule(y,x=L,u=R,c=grid,lw=.75):line(x,y,u,y,c,lw)
def dot(x,y,r,c=ink,edge=None,lw=.8):
    if c:fill(c)
    if edge:cv.setStrokeColor(color(edge));cv.setLineWidth(lw)
    cv.circle(x,H-y,r,stroke=int(bool(edge)),fill=int(bool(c)))
def diamond(x,y,r,c=copper,st=None,lw=.7):
    poly([(x,y-r),(x+r,y),(x,y+r),(x-r,y)],c,st,lw)
def polar(x,y,r,t):return (x+r*cos(t),y-r*sin(t))
def arc(x,y,r,a,b,c=teal,lw=1.2):
    N=max(12,int(abs(b-a)*r/1.4))
    poly([polar(x,y,r,a+(b-a)*i/N) for i in range(N+1)],None,c,lw,False)
def head(x,y,ang,col=teal,size=6):
    poly([(x,y),(x-size*cos(ang-.43),y-size*sin(ang-.43)),(x-size*cos(ang+.43),y-size*sin(ang+.43))],col,None)
def arrow(x,y,u,v,c=ink,lw=1.2,sz=7,dash=None):
    a=atan2(v-y,u-x)
    line(x,y,u-.68*sz*cos(a),v-.68*sz*sin(a),c,lw,dash)
    head(u,v,a,c,sz)
def txt(x,y,s,sz=11,font='ui',c=ink,al='l',track=0,limit=None):
    s=str(s)
    width=fm.stringWidth(s,font,sz)+(len(s)-1)*track
    if limit and width>limit: flags.append((page,'long',s,round(width,1),limit))
    x-=width*{'l':0,'m':.5,'r':1}[al]
    if x<2 or x+width>610:flags.append((page,'edge',s,x,width))
    for k in s:
        if k!=' ' and ord(k) not in fm.getFont(font).face.charToGlyph:
            flags.append((page,'glyph',k,font))
    fill(c);ob=cv.beginText(x,H-y)
    ob.setFont(font,sz); ob.setCharSpace(track); ob.textOut(s); ob.setCharSpace(0);cv.drawText(ob)
    return width
def cap(x,y,s,c=teal,al='l',size=8.6,track=1.15):
    return txt(x,y,s.upper(),size,'heavy',c,al,track)
def prose(x,y,s,width=516,sz=11.7,leading=17,font='body',c=ink,lines=4):
    row='';rows=[]
    for w in s.split(' '):
        if row and fm.stringWidth(row+' '+w,font,sz)>width:
            rows.append(row);row=w
        else:row=(row+' '+w).lstrip()
    rows.append(row)
    if len(rows)>lines:flags.append((page,'rows',len(rows),lines,s[:32]))
    for i,t in enumerate(rows):txt(x,y+i*leading,t,sz,font,c,limit=width+.1)
    return y+(len(rows)-1)*leading
def eq(x,y,s,sz=16,c=ink,al='m',limit=None):
    p=parser.parse('$'+s+'$',dpi=72,prop=FontProperties(size=sz))
    width=p.width
    if limit and width>limit:flags.append((page,'math',s,round(width,1),limit))
    x-=width*{'l':0,'m':.5,'r':1}[al]
    if x<3 or x+width>609:flags.append((page,'math edge',s,x,width))
    y=H-y-p.height/2+p.depth
    fill(c)
    for ft,size,code,*idx,dx,dy in p.glyphs:
        f='G'+ft.postscript_name
        if f not in mathfonts:
            fm.registerFont(TTFont(f,ft.fname));mathfonts.add(f)
        cv.setFont(f,size);cv.drawString(x+dx,y+dy,chr(code))
    for u,v,w,h in p.rects:cv.rect(x+u,y+v,w,h,stroke=0,fill=1)
def sub(y,s,detail=''):
    txt(L,y,s,8.6,'heavy',teal,'l',1.15) if s.startswith('THE SEVEN') else cap(L,y,s)
    if detail:txt(R,y,detail,9.5,'sb',slate,'r')
    rule(y+9)
def begin(n,lead):
    global page
    page=n
    title,theme,src,p=pages[n-1]
    MANIFEST.append(dict(number=n,title=title,subject=theme,intro=lead,source=src,folio=p))
    cap(L,38,'Komorebi P.',ink)
    cap(306,38,'Toward an absolute shtuka',slate,'m',8.1)
    cap(R,38,'Visual guide',teal,'r')
    rule(51,c=ink,lw=.8)
    txt(L,96,f'{n:02}',30,'body',copper)
    line(97,69,97,98,grid,1)
    cap(111,77,theme)
    sz=21.3
    while fm.stringWidth(title,'body',sz)>451:sz-=.25
    txt(110,102,title,sz,'body')
    prose(L,129,lead,sz=11.65,leading=16.6,lines=3)
def finish(heading,text):
    MANIFEST[-1].update(result=heading,discussion=text)
    rect(L,612,R-L,1.2,teal)
    txt(L,637,heading,15.1,'bold',ink,limit=512)
    prose(L,660,text,sz=11.6,leading=16.8,lines=4)
    footer(page)
    cv.showPage()
def footer(i):
    rule(735)
    if i:
        _,_,ref,p=pages[i-1]
        txt(L,756,ref+'   /   p. '+str(p),9.6,'sb',teal,limit=296)
    else:txt(L,756,AUTHOR,10.6,'bold',teal)
    if i:
        cap(393,756,'Index',teal,'m',8.1,.9)
        if i>1:arrow(455,752,433,752,teal,1.15,6.2)
        if i<12:arrow(478,752,500,752,teal,1.15,6.2)
    txt(R,756,str(offset+i+1),11,'body',slate,'r')
def index():
    global page
    page=0
    rect(0,0,W,313,ink)
    cap(L,44,'Komorebi P.    /    Realization calculus','#BFDDD7',size=8.7)
    rule(60,c='#44646A')
    txt(46,113,'Toward an',32,'body',white)
    txt(46,153,'Absolute Shtuka',32,'body',white)
    txt(48,187,'A visual guide in twelve plates',15.3,'ital','#EDBD91')
    prose(L,241,'We follow one comparison from the three marked points of a line to a question about squares in a cyclotomic tower.',260,11.5,17,'body','#EBF5F3',3)
    cx=449;cy=178
    for r in (100,106):dot(cx,cy,r,None,'#44676A',.6)
    for j in range(128):
        a=2*pi*j/128;b=5*a
        u=polar(cx,cy,100,a);v=polar(cx,cy,100,b)
        line(*u,*v,'#68BAAD' if j%2 else '#398582',.58)
    for j in range(128):
        t=2*pi*j/128
        dot(*polar(cx,cy,100,t),1.1,white if j%4 else '#FAC58D')
        if j%4==0:line(*polar(cx,cy,103,t),*polar(cx,cy,108,t),'#F3BE92',1)
    for i in [1,5,25,125]:
        line(*polar(cx,cy,100,2*pi*i/128),*polar(cx,cy,100,2*pi*i*5/128),'#FACE9F',1.4)
        dot(*polar(cx,cy,100,2*pi*i/128),2.5,'#FFDFBD')
    txt(cx,300,'Each chord joins j to 5j modulo 128.',9.5,'ui','#D8EAE8','m')
    cap(L,347,'Plate index')
    txt(R,347,'Select a title to open the plate.',10,'ui',slate,'r')
    rule(358)
    for j,(title,subject,ref,p) in enumerate(pages):
        row=j%6;x=L+(j//6)*268;y=386+row*49
        txt(x,y,f'{j+1:02}',11.2,'bold',copper)
        sz=11.5
        while fm.stringWidth(title,'body',sz)>220:sz-=.15
        txt(x+23,y,title,sz,'body',ink)
        txt(x+23,y+16,subject,9.4,'ui',slate)
        line(x,y+25,x+248,y+25,grid,.55)
    text='The source at the foot of each plate links back to the corresponding proof. Select Index to return here.' if offset else 'The references on each plate give page numbers in the collected monograph. Select Index to return here.'
    prose(L,688,text,511,10.6,15.8,'ui',slate,2)
    footer(0);cv.showPage()

def p1():
    begin(1,'We take x = 1/73. Its complement is 72/73, so the numerator at the second mark is 72 = 2³ · 3². The reciprocal at the third mark is 73. Each block below has width proportional to the logarithm of its prime.')
    sub(185,'The three local equations','a + b = c')
    for i,(z,q,a) in enumerate([('0','x','D_0=0'),('1','1-x','D_1=\\log 72'),(r'\infty','1/x',r'D_\infty=\log 73')]):
        x=134+i*172
        if i:line(x-86,210,x-86,288)
        eq(x,224,z,21,[slate,teal,copper][i])
        eq(x,249,q,15,slate)
        eq(x,277,a,17)
    sub(324,'Full contact','log (72 × 73) = log 5256')
    unit=516/log(5256)
    x=L
    for j,(p,k,c) in enumerate([(2,3,teal),(3,2,blue),(73,1,copper)]):
        b=log(p)*unit
        for i in range(k):
            rect(x,354,b-.6,48,c)
            txt(x+b/2,383,str(p),15,'bold',white,'m')
            if i:
                rect(x,444,b-.6,48,grey)
                txt(x+b/2,473,str(p),15,'body',muted,'m')
                line(x+6,485,x+b-7,451,slate,1)
            else:
                rect(x,444,b-.6,48,c)
                txt(x+b/2,473,str(p),15,'bold',white,'m')
            line(x+b/2,404,x+b/2,442,grid if i else c,.8,[2,2] if i else None)
            x+=b
    sub(524,'One contribution per prime','R = log (2 × 3 × 73) = log 438')
    eq(306,568,r'(D_0+D_1+D_\infty)-R=2\log 2+\log 3=\log 12',17)
    finish('Why the third mark matters','The height is log 73, exactly the contact at the third mark. Counting each prime once removes a factor of 12 from the full product. This calculation identifies the loss for one point. A uniform bound for the height in terms of the radical is the separate ABC problem.')

def p2():
    begin(2,'We read XYXYX from left to right. On column vectors each matrix unit sends a basis vector to the preceding one. The arrows therefore point left. Five arrows require six grades.')
    sub(184,'A six-dimensional flag','Arrows lower the weight')
    for i in range(6):
        x=83+89*i
        dot(x,253,21,fig,ink,1)
        eq(x,253,'e_'+str(i),18)
        if i:
            c=teal if i%2 else copper
            arrow(x-24,253,x-65,253,c,2,8)
            eq(x-44.5,229,'X' if i%2 else 'Y',16,c)
    eq(179,307,r'N=e_{01}+e_{23}+e_{45}',16,teal)
    eq(436,307,r'M=e_{12}+e_{34}',16,copper)
    sub(350,'Read the upper right entry','The first three grades')
    eq(306,387,r'A=I+u\,e_{01},\qquad B=I+v\,e_{12}',17)
    for i,x in enumerate((177,435)):
        c=(teal,copper)[i]
        eq(x,430,['AB','BA'][i],18,c)
        rect(x+21,449,42,33,[light,clay][i])
        for sign in (-1,1):
            t=x+sign*71
            poly([(t-sign*8,448),(t,448),(t,550),(t-sign*8,550)],None,ink,1.3,False)
        for k,a in enumerate(['1','u','uv' if not i else '0','0','1','v','0','0','1']):
            eq(x+(k%3-1)*42,466+(k//3)*33,a,17,c if k==2 else ink)
    line(306,417,306,560)
    eq(306,586,r'AB-BA=uv\,e_{02}',17)
    finish('The first place where order is visible','The two products agree on each adjacent pair of grades. In AB the rightmost factor first moves the third vector toward the second, and A carries that contribution to the first. Reversing the factors removes the two-step contribution.')

def p3():
    begin(3,'Let a = z². One step multiplies z by q. After two steps the change in a, relative to its starting value, is q⁴ − 1. We divide by 1 + q while q is still a variable.')
    sub(183,'A two-step return','q = −1')
    x=184;y=327;r=91
    for i,c in enumerate([teal,copper]):
        arc(x,y,r,i*pi,(i+1)*pi,c,2)
        a=(i+.49)*pi
        head(*polar(x,y,r,a),-pi/2-a,c,11)
        dot(*polar(x,y,r,i*pi),4.5,c)
    eq(x+r+19,y,'z',20)
    eq(x-r-23,y,'-z',20)
    eq(x,y-49,'-2',21,teal)
    eq(x,y+49,'-2',21,copper)
    eq(x,y,'-4',28)
    cap(336,246,'First step',teal)
    eq(336,277,'q-1',19,teal,'l')
    cap(336,324,'Second step',copper)
    eq(336,354,'q^2(q-1)',19,copper,'l')
    rule(380,336,558)
    eq(336,409,r'-2-2=-4\equiv4\ \mathrm{mod}\ 8',17,ink,'l')
    sub(468,'The order of operations','Cancel in the polynomial ring')
    eq(131,531,r'\frac{q^4-1}{1+q}',22)
    arrow(193,531,247,531,teal)
    eq(329,531,r'(q-1)(1+q^2)',18)
    arrow(411,531,465,531,teal)
    eq(511,531,'-4',22,copper)
    for x,s in [(131,'Formal quotient'),(329,'Polynomial'),(511,'Value at −1')]:
        txt(x,577,s,10.8,'sb',slate,'m')
    finish('The endpoints agree, yet the divided change survives','Substitution before cancellation gives 0/0. In the polynomial ring the quotient has a unique value at −1. On two adjacent grades the matrix unit squares to zero, so the entries from the two steps add. Their sum is still visible modulo eight.')

def p4():
    begin(4,'A term of weight gap j and deformation order r belongs to layer k = j + r. Moving along a diagonal preserves k. In the inductive comparison, a single multiplier clears the entire layer.')
    sub(183,'THE SEVEN LAYERS FOR d = 5 AND L = 3','Each cell gives k')
    txt(340,224,'WEIGHT GAP   j',8.6,'heavy',slate,'m',1.15)
    for j in range(5):eq(165+87*j,250,str(j+1),14,slate)
    for r in range(3):
        y=284+r*48
        eq(78,y,'r='+str(r),14,slate)
        for j in range(5):
            x=165+j*87;k=j+1+r
            rect(x-42,y-22,84,44,teal if k==4 else [grey,light][k%2])
            eq(x,y,str(k),20,white if k==4 else ink)
    for i in range(2):
        x=426-i*87;y=284+i*48
        line(x-16,y+9,x-71,y+39,sea,2.2)
    txt(337,429,'The three highlighted entries share the factor 4.',11,'sb',teal,'m')
    sub(466,'A universal multiplier and two exact values','Theorems 6.8, 26.1 and 26.5')
    eq(306,507,r'C(d,L)\ \mid\ (d+L-1)!',20)
    line(306,533,306,596)
    for x,desc,a,c in [(177,'Equality at order three',r'C(5,3)=7!=5040',teal),(435,'Strict at order four',r'C(1,4)=12<4!',copper)]:
        txt(x,549,desc,10.8,'sb',c,'m')
        eq(x,578,a,18)
    finish('What the factorial controls','With the graded map fixed and the adjacent residues matched, the successive layers give the factorial upper bound for the common denominator. Equality needs a lower bound. The example in weights zero and one shows why that distinction matters.')

def p5():
    begin(5,'The five weights of the representation for n = 3 are −2, −1, 0, 1 and 2. In the second exterior power we choose two distinct weights. Their sum gives the exponent of q, and the number of pairs gives its coefficient.')
    sub(183,'The ten basis vectors','Each rectangle contains one pair')
    pairs=list(itertools.combinations(range(-2,3),2))
    for j in range(-3,4):
        x=306+j*73
        col=teal if j<0 else copper if j>0 else ink
        group=[(a,b) for a,b in pairs if a+b==j]
        for i,(a,b) in enumerate(group):
            y=372-i*57
            rect(x-34,y-56,68,54,col)
            eq(x,y-30,f'({a},{b})',14.7,white)
        eq(x,389,str(j),16,col)
        eq(x,354-len(group)*57,str(len(group)),17,col)
    rule(371,c=ink)
    cap(306,418,'Sum of the two weights',slate,'m')
    sub(458,'Read the trace from left to right','Symmetry pairs opposite exponents')
    eq(306,513,r'-a_3(q)=q^{-3}+q^{-2}+2q^{-1}+2+2q+q^2+q^3',18)
    eq(306,567,r'-a_3(1)=1+1+2+2+2+1+1=10',17,teal)
    finish('A Laurent polynomial from an integral basis','Each pair contributes one monomial. Negating both weights and reordering them gives the symmetry under inversion of q. The minus sign in the formula comes from the factor (−1)³ in the definition of the signed trace.')

def p6():
    begin(6,'On the punctured chart, a choice from y consists of a root x and a Witt witness z. The equation below records both. We compare two choices by going back along the second arrow and forward along the first.')
    eq(306,194,r'[x]^p+[y]^p-1=d\,z',21)
    rule(220)
    def node(x,y,s,c):
        dot(x,y,19,white,c,1.2)
        eq(x,y,s,16,c)
    for i in (0,1):
        x=173+264*i
        cap(x,246,['Two choices','Three choices'][i],slate,'m')
        node(x,296,['y','x_3'][i],copper if i==0 else teal)
        node(x-83,413,'x_1',teal)
        node(x+83,413,'x_2',teal)
        arrow(x+60,413,x-60,413,teal,1.6,8)
        eq(x,398,'J_{12}',15,teal)
        for s in [-1,1]:
            c=copper if not i else teal
            arrow(x+13*s,315,x+70*s,394,c,1.6,8)
            label=('C_1' if s<0 else 'C_2') if i==0 else ('J_{13}' if s<0 else 'J_{23}')
            eq(x+65*s,346,label,16,c)
        eq(x,464,[r'C_1=J_{12}C_2',r'J_{12}J_{23}=J_{13}'][i],18)
    line(305,264,305,478)
    sub(505,'Project in the last variable','π extracts the coefficient of 1')
    eq(306,560,r'C_*=(1\otimes\pi)J_{12},\qquad C=C_*(\pi C_*)^{-1},\qquad \pi C=I',17)
    finish('Where the normalization enters','We start with the given first-chart matrices J. Applying the linear retraction to the triple identity gives a compatible family. The final right factor fixes the projected value to be the identity. This determines the first mixed value before regularization of the y frame.')

def p7():
    begin(7,'Write Q = exp(v). Inversion sends v to −v. The trace z = Q + 1/Q − 2 forgets the sign of v. We measure length in the inversion-invariant frame, with the primitive generator normalized at the identity.')
    sub(183,'The positive trace ray','z = 2 cosh(v) − 2')
    X=lambda t:306+t*130
    Y=lambda z:441-57*z
    for j in [1,2,3]:
        rule(Y(j),69,548,grid,.58)
        eq(57,Y(j),str(j),12,slate)
    arrow(68,441,551,441,ink,.95)
    arrow(306,448,306,209,ink,.95)
    eq(563,441,'v',14)
    eq(294,216,'z',14)
    for s in (-1,1):
        c=teal if s<0 else copper
        coords=[(X(s*i/100),Y(2*cosh(i/100)-2)) for i in range(172)]
        poly(coords,None,c,2.5,False)
        x=X(s*log(4));y=Y(2.25)
        line(x,442,x,y,c,.8,[3,3])
        line(x,y,306,y,c,.8,[3,3])
        dot(x,y,4.2,c,white,.9)
        eq(x,464,r'-\log 4' if s<0 else r'\log 4',15,c)
        eq(x+s*(-47),y-18,r'Q=1/4' if s<0 else 'Q=4',15,c)
    dot(306,441,3.3,ink)
    rect(272,Y(2.25)-13,68,26,white)
    eq(306,Y(2.25),'z=9/4',14)
    eq(306,465,'0',13,slate)
    sub(501,'One lattice coefficient for both orientations','Continuous value at zero equal to 1')
    eq(306,560,r'\sqrt{A(z)}=\frac{2\,\mathrm{arsinh}(\sqrt{z}/2)}{\sqrt{z}},\qquad \sqrt{A(9/4)}=\frac{2\log 4}{3}',19)
    finish('The frame matters for the metric','Returning to the cyclic frame gives the coefficient H(Q) = log(Q)/(Q − 1). The norm of that frame vector is its reciprocal. The measured determinant in these frames follows by taking tensor powers. The integral lattice still has to be identified in an independent realization.')

def p8():
    begin(8,'A shear can preserve every volume and still move a lattice. In the planar model we keep the horizontal vector fixed and shift each row to the left by one eighth of a unit. The two sets of points agree again at row eight.')
    sub(183,'An ordinary planar model','Unit spacing in both directions')
    x0=80;bottom=468;step=30
    for y in range(9):
        Y=bottom-y*step
        rule(Y,70,333,grid,.55)
        txt(58,Y+3,str(y),9.6,'sb',slate,'m')
    for i in range(9):
        x=x0+i*step
        line(x,bottom,x,bottom-8*step,grid,.65)
        if i:line(x,bottom,x-step,bottom-8*step,gold,.85)
    for j in range(9):
        Y=bottom-j*step
        for i in range(9):
            x=x0+i*step
            if j in (0,8):diamond(x,Y,4.5,ink)
            else:
                dot(x,Y,3.1,teal)
                if i:diamond(x-step*j/8,Y,3.45,copper)
    cap(358,229,'Lattice generators',slate)
    dot(366,260,3.7,teal)
    eq(383,260,r'(1,0),\ (0,1)',15,teal,'l')
    diamond(366,296,4,copper)
    eq(383,296,r'(1,0),\ (-1/8,1)',15,copper,'l')
    diamond(366,332,4.5,ink)
    txt(383,336,'Common points',11.3,'sb')
    rule(358,358,562)
    prose(358,382,'The horizontal shift in row j is −j/8. It is integral exactly when 8 divides j. The intersection has index eight in each lattice.',202,11.4,16.5,lines=6)
    sub(505,'The formal comparison in length two','Both lattices contain the first two basis vectors')
    eq(306,546,r'e_2\quad\longmapsto\quad e_2-\frac{u^2}{24}\,e_0',19)
    eq(306,585,r'B=\mathbb{Z}_p[[u]],\qquad \det\Lambda^\prime=\det\Lambda',16)
    finish('The two quotient modules detect the difference','For either formal lattice, the quotient by the intersection is B/8B at two and B/3B at three. The factor u² is regular modulo these powers. The planar picture models divisibility at two only. The formal quotient still contains the variable u.')

def p9():
    begin(9,'We compare the products at N = 16 in characteristic two. A vertical chord joins the two indices exchanged by reflection. The first product uses every residue modulo 16. The second uses only odd residues modulo 32.')
    sub(183,'Reflection across the horizontal axis','Fixed indices are marked by diamonds')
    for i,cx in enumerate([177,435]):
        y=348;r=94;mod=16*(1+i)
        cap(cx,222,['Winding product','Prime product'][i],teal if i==0 else blue,'m')
        dot(cx,y,r,None,grid,1)
        line(cx-r-4,y,cx+r+4,y,grid,.85,[3,2])
        for j in range(i,mod,i+1):
            a=2*pi*j/mod
            u,v=polar(cx,y,r,a)
            if j*2<mod and j:line(u,v,u,2*y-v,teal if not i else blue,1.55)
            if (2*j)%mod:dot(u,v,3.7,teal if not i else blue,white,.5)
            else:diamond(u,v,5.5,copper)
            x,t=polar(cx,y,r+16,a)
            txt(x,t+3.5,str(j),10.4,'sb',copper if (2*j)%mod==0 else ink,'m')
        eq(cx,495,[r'j\longleftrightarrow -j\ \mathrm{mod}\ 16',r'm\longleftrightarrow 32-m'][i],16)
        txt(cx,524,['Seven pairs and two fixed indices','Eight pairs and no fixed indices'][i],10.8,'sb',slate,'m')
    rule(543)
    eq(306,577,r'd^2+d=\frac{1}{z}+\frac{1}{\overline{\Psi}_h(z)},\qquad \overline{d}_h=d,\qquad\overline{d}_F=0',17.5)
    finish('What remains after passage to the limit','In the winding product the unpaired terms supply the correction in the equation for d, whose constant term is zero. For the prime product, pairing and the coefficient estimates force the reduced shear to vanish. Frobenius still acts on the coefficients.')

def p10():
    begin(10,'Set η = exp(iπ/16). We follow the extended arc from 1 to η⁵. The square root of the polynomial below picks up a half-turn in total from the two positive bypasses. This changes its sign relative to the transformed ratio.')
    eq(306,199,r'p(v)=(v^4+1)(v^4+i)(v^8+i)',19)
    sub(237,'Continued argument of the square-root ratio','Units of π')
    X=lambda j:90+j*87
    Y=lambda phi:526-102*phi
    for t,s in [(0,'0'),(.5,'1/2'),(1,'1'),(1.5,'3/2'),(2,'2')]:
        rule(Y(t),90,539,grid,.65)
        eq(68,Y(t),s,12,slate)
    for i in range(6):
        x=X(i)
        line(x,278,x,526,grid,.6,[2,3])
        eq(x,550,('1' if not i else (r'\eta' if i==1 else r'\eta^'+str(i))),15,copper if i in [3,4] else ink)
    line(X(0),Y(0),X(5),Y(1.25),blue,1.5,[4,3])
    for i,j,k in [(0,3,0),(3,4,.5),(4,5,1)]:
        line(X(i),Y(i/4+k),X(j),Y(j/4+k),teal,2.7)
        if j!=5:
            y=Y(j/4+k)
            arrow(X(j),y-4,X(j),y-46,copper,1.6,7)
            rect(X(j)-45,y-35,36,18,white)
            eq(X(j)-27,y-26,'+1/2',13,copper)
            for h in (y,y-51): dot(X(j),h,3.2,white,copper,1.15)
    dot(X(5),Y(1.25),4,blue)
    dot(X(5),Y(2.25),4,teal)
    eq(550,Y(1.25),'5/4',13,blue)
    eq(550,Y(2.25),'9/4',13,teal)
    rect(98,279,186,74,white)
    cap(105,294,'Two simple zeros',ink)
    prose(105,319,'The factor v⁸ + i vanishes at η³. The factor v⁴ + 1 vanishes at η⁴.',180,11.5,17,lines=4)
    line(84,585,112,585,teal,2.4)
    txt(122,589,'Continuation along the arc',10.5,'sb',teal)
    line(316,585,344,585,blue,1.55,[4,3])
    txt(354,589,'Linear drift to the transformed value',10.5,'sb',blue)
    finish('A difference of π determines the sheet','Between zeros the square-root argument grows as 4θ. Each positive bypass adds π/2. The endpoint arguments are 9π/4 and 5π/4, so the ratio has sign −1. In the slope-five calculation this sign cancels the initial difference of two modulo four.')

def p11():
    begin(11,'Over the field of two elements we change a solution by adding a series B with zero constant term. For a monomial of index j, the first degree affected by the resulting difference is λ(j). We group the indices by their power of two.')
    eq(306,197,r'B(z)\longmapsto B(z)+B(z+z^3+z^5)',19)
    sub(232,'The first affected degree','j = 2ᵉ b  with b odd')
    for i in range(4):
        y=283+60*i
        eq(72,y,'e='+str(i),14,slate)
        for j in range(6):
            x=134+j*78
            if j:arrow(x-56,y,x-22,y,teal,1.25,6.5)
            if j==0:diamond(x,y,22,clay,copper,1.1)
            else:dot(x,y,18,light,teal,.7)
            eq(x,y,str((2*j+1)*2**i),16,copper if not j else teal)
        txt(551,y+3,'…',13,'bold',teal,'m')
    rule(503)
    diamond(62,532,5,copper)
    txt(76,536,'No incoming arrow',10.6,'sb',copper)
    arrow(267,532,297,532,teal,1.35,6.5)
    txt(308,536,'Leading degree after cancellation',10.6,'sb',teal)
    eq(306,577,r'\lambda(2^e b)=2^e(b+2)',20)
    finish('Why the powers of two require a separate proof','Every positive index other than a power of two occurs once as a leading degree. Lemma 15.2 excludes contributions at those indices even from higher terms. Theorem 16.1 proves agreement there for every solution, so the remaining coefficients can be adjusted successively.')

def p12():
    begin(12,'Each row gives an approximate square root in powers of π = η − 1. A bar at exponent k marks a coefficient of one. The right column gives the valuation before we remove the even power of π and test the remaining unit.')
    sub(180,'The twenty-four witnesses','Exponents of π in the root polynomial')
    x0=102;dx=3.14;sy=11.6
    eq(62,211,'m',13,slate)
    eq(544,211,'d_m',13,slate)
    for k in [0,16,32,48,64,80,96,112,127]:
        txt(x0+(k+.5)*dx,214,str(k),8.8,'sb',slate,'m')
    for i,row in enumerate(cert):
        y=224+i*sy+(5 if i>=15 else 0)
        col=teal if i<15 else blue
        n=64 if i<15 else 128
        rect(x0,y,n*dx,sy-1.4,grey if i%2==0 else '#E7EFEE')
        txt(62,y+8.1,str(i+1),9.6,'mono',col,'m')
        txt(544,y+8.1,str(row['valuation']),9.6,'mono',slate,'m')
        for k in row['root']:rect(x0+k*dx+.16,y,dx-.32,sy-1.4,col)
    for i in range(9):
        x=x0+16*i*dx
        line(x,220 if i<=4 else 403,x,509,muted,.35)
    eq(405,289,'n=64',14,teal)
    prose(325,315,'These fifteen polynomials use only the first 64 positions. The table below uses 128.',172,10.3,15,'ui',slate,4)
    eq(405,385,'n=128',14,blue)
    sub(537,'From the kernel to the full group','One common choice of solutions')
    for x,s,t in [(125,'M=23','Odd part at most 23'),(306,r'm\leq22','Full group, shear indices'),(487,r'2m+1\leq45','Through length 46')]:
        eq(x,568,s,16)
        txt(x,594,t,10,'sb',slate,'m')
    for x in (215,397):arrow(x-14,571,x+14,571,copper,1.45,7)
    finish('The next odd index is 25','Doubling extends the kernel result to every index with odd part at most 23. For the full group we obtain the first-tangent comparison modulo four through word length 46. A uniform proof of the square-class identity (18.1) remains open. Independent recognition of an absolute shtuka is a further open problem.')

def draw(n):
    global cv,offset
    offset=n
    MANIFEST.clear()
    cv=pdf()
    index()
    for plate in [p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12]:plate()
    return cv.getpdfdata()

def target(d,page,area,dest):
    d[page].insert_link(dict(kind=fitz.LINK_GOTO,**{'from':fitz.Rect(area)},page=dest,to=fitz.Point(0,0),zoom=0))
def outline(d,n):
    if not n:
        d.set_toc([[1,'A visual guide',1]]+[[2,f'{i:02}   {p[0]}',i+1] for i,p in enumerate(pages,1)])
        return
    # Append without rebuilding the 391 existing (including named) destinations.
    def ref(z):return f'{z} 0 R'
    def get(z,k):return int(d.xref_get_key(z,k)[1].split()[0])
    root=get(d.pdf_catalog(),'Outlines')
    last=get(root,'Last')
    nodes=[d.get_new_xref() for _ in range(13)]
    for i,node in enumerate(nodes):
        title='A visual guide in twelve plates' if not i else f'{i:02}   {pages[i-1][0]}'
        parts=[f'/Title {fitz.get_pdf_str(title)}',f'/Parent {ref(root if i==0 else nodes[0])}',f'/Dest [{ref(d.page_xref(n+i))} /Fit]']
        if not i:
            parts.extend([f'/Prev {ref(last)}',f'/First {ref(nodes[1])}',f'/Last {ref(nodes[-1])}','/Count -12'])
        else:
            if i>1:parts.append(f'/Prev {ref(nodes[i-1])}')
            if i<12:parts.append(f'/Next {ref(nodes[i+1])}')
        d.update_object(node,'<<'+' '.join(parts)+'>>')
    d.xref_set_key(last,'Next',ref(nodes[0]))
    d.xref_set_key(root,'Last',ref(nodes[0]))
    d.xref_set_key(root,'Count',str(get(root,'Count')+1))

def backrefs(d,n):
    global cv
    cv=pdf()
    for p,i in boundaries.items():
        cap(81,754,'Visual guide',teal,'l',8,.85)
        if i:
            txt(169,754,f'{i:02}',9,'bold',copper)
            txt(194,754,pages[i-1][0],9.4,'body',slate)
        else:
            txt(169,754,'Index to the twelve illustrated plates',9.4,'body',slate)
        arrow(472,751,494,751,teal,1,6)
        txt(528,754,str(n+i+1),9.6,'sb',teal,'r')
        cv.showPage()
    with fitz.open(stream=cv.getpdfdata(),filetype='pdf') as tabs:
        for j,(p,i) in enumerate(boundaries.items()):
            d[p-1].show_pdf_page(fitz.Rect(78,739,533,763),tabs,j,clip=fitz.Rect(78,739,533,763))
            target(d,p-1,[78,739,533,763],n+i)

def guide(n):
    raw=fitz.open(stream=draw(n),filetype='pdf')
    assert len(raw)==13
    if n:
        d=fitz.open(BASE)
        assert len(d)==n
        d.insert_pdf(raw)
        backrefs(d,n)
    else:d=raw
    for j in range(12):
        x=L+268*(j//6);y=386+49*(j%6)
        target(d,n,[x,y-18,x+248,y+20],n+1+j)
        k=n+1+j
        if n:target(d,k,[46,740,345,768],pages[j][3]-1)
        target(d,k,[365,739,417,767],n)
        if j:target(d,k,[426,739,463,767],k-1)
        if j<11:target(d,k,[470,739,511,767],k+1)
    outline(d,n)
    meta=d.metadata
    meta.update(title=TITLE+(' — Illustrated edition' if n else ' — A visual guide'),author=AUTHOR,subject='Realization calculus, integral comparison and ordered paths')
    d.set_metadata(meta)
    output=OUT/('Toward_an_Absolute_Shtuka_Illustrated.pdf' if n else 'Komorebi_Visual_Guide.pdf')
    d.save(output,deflate=True,no_new_id=True,garbage=0)
    d.close()
    return output

if __name__=='__main__':
    a=guide(0)
    b=guide(262)
    assert not flags,flags
    (OUT/'plates.json').write_text(json.dumps(MANIFEST,ensure_ascii=False,indent=2),encoding='utf8')
    print(a,b)
