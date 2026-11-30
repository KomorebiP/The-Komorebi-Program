"""Bounded exact four-lane fixed-model synthesis over Q. Requires SymPy 1.14."""
import argparse,gzip,hashlib,json,re
from pathlib import Path
import sympy as s
x=s.Symbol('x');z=s.Symbol('z')
MODEL_SHA='6ddf5cced9392db4fcda6f550727dff113cb94fbd7d84fdc926dce00319fd7a8'
CAPS=dict(input_degree=32,input_digits=256,max_shift=3,max_degree=3,columns=64,identity_degree=512)
def poly(a,v):return s.Poly.from_list(list(reversed([s.Rational(c) for c in a])),v,domain=s.QQ)
def wire(p):return [str(p.nth(i)) for i in range(max(0,p.degree())+1)]
def dyadic(q):
    reflected=poly([q.nth(i)*(-1)**i for i in range(q.degree()+1)],x)
    l=s.lcm(q,reflected);assert all(l.nth(i)==0 for i in range(1,l.degree()+1,2))
    out=poly([l.nth(i) for i in range(0,l.degree()+1,2)],x);return out.mul_ground(1/out.nth(0))
def lanes(model):
    p=poly(model['p'],x);q=poly(model['q'],x)
    if q.nth(0)==0:raise ValueError('Nonregular input')
    # A denominator need not be minimal: this divisibility certificate alone
    # proves exact lane extraction, including improper rational transients.
    d=dyadic(dyadic(q));lift=poly([d.nth(i//4) if i%4==0 else 0 for i in range(4*d.degree()+1)],x)
    u=s.exquo(p*lift,q);nums=[poly([u.nth(i) for i in range(r,max(r,int(u.degree()))+1,4)],z) for r in range(4)] if not u.is_zero else [poly([0],z)]*4
    dz=poly(wire(d),z)
    assert q*u==p*lift
    return dz,nums
def binding(row):return dict(id='SINS:A%06d'%row['id'],archive_id=row['id'],offset=row['offset'],p=list(map(str,row['p'])),q=list(map(str,row['q'])))
def construct(source,target,max_shift=3,max_degree=3):
    for m in [source,target]:
        for coefficients in [m['p'],m['q']]:
            if not isinstance(coefficients,list) or not coefficients or any(type(c) not in [int,str] or not re.fullmatch(r'-?(0|[1-9][0-9]*)',str(c)) for c in coefficients):raise ValueError('nonempty integer coefficient arrays required')
        if max(len(m['p']),len(m['q']))-1>CAPS['input_degree']:return dict(status='unavailable',reason='input degree cap',caps=CAPS)
        if any(len(str(c).lstrip('-'))>CAPS['input_digits'] for c in m['p']+m['q']):return dict(status='unavailable',reason='input coefficient cap',caps=CAPS)
    if not(0<=max_shift<=3 and 0<=max_degree<=3):raise ValueError('basis resource cap')
    ds,us=lanes(source);dt,ut=lanes(target);den=ds.as_expr()**(max_degree+1)*dt.as_expr()
    if s.degree(den,z)>CAPS['identity_degree']:return dict(status='unavailable',reason='identity degree cap',caps=CAPS)
    basis=[];words=[];seen=set()
    for j,u in enumerate(us):
        f=u.as_expr()/ds.as_expr()
        for k in range(max_shift+1):
            g=f
            for d in range(max_degree+1):
                g=s.cancel(g);key=str(g)
                if g!=0 and key not in seen:seen.add(key);basis.append(poly(s.Poly(s.cancel(g*den),z).all_coeffs()[::-1],z));words.append((j,k,d))
                g=z*s.diff(g,z)
            f=s.cancel((f-s.cancel(f).subs(z,0))/z)
    rhs=[s.Poly(s.cancel(u.as_expr()*den/dt.as_expr()),z,domain=s.QQ) for u in ut]
    degree=max([int(p.degree()) for p in basis+rhs if not p.is_zero]+[0])
    if degree>CAPS['identity_degree']:return dict(status='unavailable',reason='identity degree cap',caps=CAPS)
    matrix=s.Matrix([[p.nth(i) for p in basis] for i in range(degree+1)])
    operators=[]
    for r,p in enumerate(rhs):
        if not basis:
            if not p.is_zero:return dict(status='unavailable',reason='target outside the declared finite basis',failed_lane=r,caps=CAPS)
            operators.append([]);continue
        try:answer,params=matrix.gauss_jordan_solve(s.Matrix([p.nth(i) for i in range(degree+1)]))
        except ValueError:return dict(status='unavailable',reason='target outside the declared finite basis',failed_lane=r,caps=CAPS)
        answer=answer.xreplace({v:0 for v in params});operators.append([dict(source_lane=j,shift=k,degree=d,coefficient=str(c)) for (j,k,d),c in zip(words,answer) if c])
    cert=dict(schema='SOV01-four-lane-operator-v1',record_id='SOV01:operator:A%06d:A%06d:v1'%(source['id'],target['id']),author='Komorebi P.',scope='full aligned local index n>=0; fixed endpoints over Q',source_identity='CONDITIONAL',models_sha256=MODEL_SHA,source=binding(source),target=binding(target),basis=dict(max_shift=max_shift,max_degree=max_degree,nonzero_distinct_columns=len(basis)),source_lanes=dict(denominator=wire(ds),numerators=[wire(p) for p in us]),target_lanes=dict(denominator=wire(dt),numerators=[wire(p) for p in ut]),operators=operators)
    compact=lambda o:len(json.dumps(o,separators=(',',':'),sort_keys=True).encode())
    cert['description_bytes']=dict(source=compact(cert['source']),target=compact(cert['target']),operator=compact(operators),certificate_without_cost_field=compact(cert),encoding='UTF-8 compact JSON, sorted keys; source/operator/certificate reported separately; no optimality claim')
    return dict(status='constructed',certificate=cert)
def read_models(path):
    raw=Path(path).read_bytes()
    if hashlib.sha256(raw).hexdigest()!=MODEL_SHA:raise ValueError('Model source changed')
    return {r['id']:r for r in map(json.loads,gzip.decompress(raw).splitlines())}
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--models',required=True,type=Path);ap.add_argument('--source',required=True,type=int);ap.add_argument('--target',required=True,type=int);ap.add_argument('--output',required=True,type=Path);ap.add_argument('--max-shift',type=int,default=3);ap.add_argument('--max-degree',type=int,default=3);a=ap.parse_args();models=read_models(a.models);out=construct(models[a.source],models[a.target],a.max_shift,a.max_degree);a.output.parent.mkdir(parents=True,exist_ok=True);a.output.write_text(json.dumps(out,indent=2)+'\n');print(out['status'])
if __name__=='__main__':main()
