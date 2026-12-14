"""Komorebi P. Integrated figures for Toward an Absolute Shtuka.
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
evidence=json.loads((ROOT.parent/'checks/155/finite.json').read_text('utf8'))
cert=evidence['level128']+evidence['level256']
MANIFEST=[]
flags=[]
mathfonts=set()

def pdf():
    return canvas.Canvas(io.BytesIO(),pagesize=(W,H),invariant=1,pageCompression=1,initialFontName='body')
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
def p1():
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

def p2():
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

def p3():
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

def p4():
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

def p5():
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

def p6():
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

def p7():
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

def p8():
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

def p9():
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

def p10():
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

def p11():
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

def p12():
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

# The proof uses the same additive bit for both paths.
def p13():
    sub(184,'The eight odd exponents','m = 3, N = 16')
    # j=0..7, e_j=[z]B_{-j}, e=00100010.
    for j in range(8):
        x=92+61*j
        txt(x,227,str(2*j+1),13.5,'sb',ink,'m')
        dot(x,266,18,teal if j in [2,6] else grey)
        txt(x,271,'1' if j in [2,6] else '0',14.5,'heavy',white if j in [2,6] else slate,'m')
    for j in range(4):
        x=92+61*j;right=92+61*(7-j)
        y=420-j*38
        c=teal if j in (1,2) else muted
        mid=(x+right)/2
        a=(right-x)/2
        poly([(mid-a*cos(pi*k/120),287+(y-287)*sin(pi*k/120)) for k in range(121)],None,c,1.45,False)
        dot(mid,y,11,c,white,1)
        txt(mid,y+3.8,'1' if j in [1,2] else '0',11,'heavy',white,'m')
    sub(464,'One bit per opposite pair','The sum is taken modulo two')
    for j in range(4):
        x=111+130*j
        c=teal if j in [1,2] else slate
        eq(x,511,f'({2*j+1},{15-2*j})',17,c)
        eq(x,549,['0+0=0','0+1=1','1+0=1','0+0=0'][j],16,c)
    eq(306,590,r'(1-\rho^3)(1-\rho^5)\ \sim\ 1+4(\pi^{-3}+\pi^{-9})',17)

def p14():
    sub(185,'Order after diagonal restoration','Indices 1 to 16')
    X=lambda i:74+(i-1)*31.3
    Y=lambda t:377-11.2*t
    for n in (-15,-10,-5,0,5,10,15):
        y=Y(n)
        rule(y,70,558,ink if n==0 else grid,.8 if n==0 else .45)
        eq(55,y,str(n),10.5,slate)
    for j in range(1,17):
        k=j&-j;m=j//k
        v=k*(m-2)+1
        x=X(j)
        c=teal if v>=0 else copper
        if v:rect(x-7,min(Y(0),Y(v)),14,abs(Y(0)-Y(v)),c)
        else:dot(x,Y(0),3,c)
        eq(x,Y(v)+(-11 if v>=0 else 12),str(v),11.6,c)
        eq(x,581,str(j),12.5,c if v<0 else ink)
    cap(306,601,'Shear index',slate,'m')

def export():
    global cv,page,begin,finish
    def start(n,lead):
        global page
        page=n
    begin=start
    finish=lambda *args:None
    out=ROOT.parent/'paper'/'figures'
    out.mkdir(exist_ok=True)
    for n,plate in enumerate([p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14],1):
        page=n
        cv=pdf()
        plate()
        with fitz.open(stream=cv.getpdfdata(),filetype='pdf') as d:
            pg=d[0]
            pg.set_cropbox(fitz.Rect(35,166,577,611))
            pg.set_mediabox(fitz.Rect(35,181,577,626))
            d.set_metadata({'author':AUTHOR,'title':'Figure '+str(n)})
            d.save(out/f'plate-{n:02}.pdf',no_new_id=True,deflate=True)
    assert not flags,flags
if __name__=='__main__': export()
