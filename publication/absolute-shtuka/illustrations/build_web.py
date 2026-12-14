from pathlib import Path
import json,math
D=Path(__file__).resolve().parent
data=json.loads((D.parent/'checks/155/finite.json').read_text(encoding='utf8'))
rows=data['level128']+data['level256']
for row in rows:
    row['hex']=f"{sum(1<<k for k in row['root']):0{16 if row['m']<=15 else 32}X}"
def dot(j):
    return (100+94*math.cos(j*math.pi/64),100-94*math.sin(j*math.pi/64))
svg='<svg viewBox="0 0 200 200" role="img" aria-label="Multiplication by five on 128 equally spaced points of a circle.">'
for j in range(128):
    x,y=dot(j);u,v=dot(j*5)
    col='#ffd099' if j in (1,5,25,125) else ('#79cec1' if j%2 else '#3c827e')
    svg+=f'<path d="M{x:.2f} {y:.2f} L{u:.2f} {v:.2f}" stroke="{col}" stroke-width="0.72"/>'
for j in range(128):
    x,y=dot(j)
    svg+=f'<circle cx="{x:.2f}" cy="{y:.2f}" r="1.2" fill="#ebf6f1"/>'
svg+='</svg>'
def button(i):
    j=i
    while not j%2:j//=2
    state='direct' if i<=24 else 'covered' if j<=23 else 'beyond'
    label={'direct':'direct certificate','covered':'kernel by doubling','beyond':'outside the table range'}[state]
    if j==1:state+=' power';label+=', power of two'
    if j==23:state+=' family'
    return f'<button class="{state}" aria-label="Index {i}, {label}" data-index="{i}" aria-pressed="{str(i==23).lower()}">{i}</button>'
row=rows[22]
table=''.join(f"<tr><td>{r['m']}</td><td>{64 if r['m']<16 else 128}</td><td>{r['valuation']}</td><td>{r['hex']}</td></tr>" for r in rows)
v=dict(ROSETTE=svg,DATA=json.dumps(rows,separators=(',',':')),PICKS=''.join(button(j) for j in (22,23,24,25,32,46,50)),
       CELLS=''.join(button(i) for i in range(1,129)),TABLE=table,
       ROWS=''.join('<option value="%s"%s>Row %s</option>'%(i,' selected' if i==23 else '',i) for i in range(1,25)),
       TERMS='n = 128   ·   valuation 122   ·   '+str(len(row['root']))+' terms',HEX='R(23) = 0x'+row['hex'],
       BITS=''.join('<span class="%s">%d</span>'%('one' if i in row['root'] else '',i) for i in range(128)),
       ACC='Occupied exponents of π are '+', '.join(map(str,row['root']))+'.',
       BOUND='The recorded residual after division has valuation at least 257, strictly greater than 2v(2) = 256. This is the inequality used in the Newton correction.')
html=(D/'template.html').read_text(encoding='utf8')
for key,value in v.items():html=html.replace('@@'+key+'@@',value)
assert '@@' not in html
(D/'build').mkdir(exist_ok=True)
(D/'build/Why_length_46.html').write_bytes(html.encode('utf8'))
