"""SUT-01 bounded exact tail synthesis; SymPy producer, not the checker.

Retain the full source lanes. Solve B_r = sum c*m^d*S^k A_j + E_r,
where E_r is polynomial DATA, not an operator applied to the source.
"""
import argparse,json,re
from pathlib import Path
import sympy as s
from full_construct import lanes,poly,wire,binding,read_models,MODEL_SHA

z=s.Symbol('z')
CAPS=dict(input_degree=32,input_digits=256,max_shift=3,max_degree=3,
          operator_columns=64,residual_degree=8,residual_columns=9,identity_degree=512)
SCHEMA='SUT01-tail-operator-v1'
SCOPE='eventual aligned local index m>=0; fixed endpoints over Q; finite correction is DATA'
ACCOUNTING='Disjoint JSON value bytes: source + target + operator + boundary + other_payload = full_payload. Boundary includes residuals and boundary values. Do not add the total to its components.'

def compact(o):return len(json.dumps(o,separators=(',',':'),sort_keys=True,ensure_ascii=False).encode('utf-8'))
def costs(cert):
    c=dict(source=compact(cert['source']),target=compact(cert['target']),operator=compact(cert['operators']),
           boundary=compact(cert['residuals'])+compact(cert['boundary']),other_payload=0,full_payload=0,
           encoding='UTF-8 compact JSON; sorted keys; complete certificate includes this cost field',accounting=ACCOUNTING)
    cert['description_bytes']=c
    components=sum(c[k] for k in ['source','target','operator','boundary'])
    for _ in range(16):
        n=compact(cert);other=n-components
        if c['full_payload']==n and c['other_payload']==other:return
        c['full_payload']=n;c['other_payload']=other
    raise ArithmeticError('cost fixed point failed')

def guard_output(path,packet_root=None):
    packet_root=Path(packet_root or Path(__file__).resolve().parents[1]).resolve()
    if (packet_root/'MANIFEST_SHA256.json').is_file() and Path(path).resolve().is_relative_to(packet_root):
        raise ValueError('sealed packet: output must be outside the packet root')

def validate(m):
    if type(m.get('id')) is not int or not 0<=m['id']<1000000 or type(m.get('offset')) is not int:raise ValueError('integer model ID/offset required')
    for a in [m['p'],m['q']]:
        if not isinstance(a,list) or not a or any(type(c) not in [int,str] or not re.fullmatch(r'-?(0|[1-9][0-9]*)',str(c)) for c in a):raise ValueError('nonempty integer coefficient arrays required')
    if max(len(m['p']),len(m['q']))-1>CAPS['input_degree']:return 'input degree cap'
    if any(len(str(c).lstrip('-'))>CAPS['input_digits'] for c in m['p']+m['q']):return 'input coefficient cap'
    if int(m['q'][0])==0:raise ValueError('nonregular input')
    return None

def construct(source,target,max_shift=3,max_degree=3,residual_degree=8):
    if s.__version__!='1.14.0':raise RuntimeError('this producer is pinned to SymPy 1.14.0')
    for m in [source,target]:
        reason=validate(m)
        if reason:return dict(status='unavailable',reason=reason,caps=CAPS)
    for v,limit in [(max_shift,3),(max_degree,3),(residual_degree,8)]:
        if type(v) is not int or not 0<=v<=limit:raise ValueError('basis resource cap')
    ds,us=lanes(source);dt,ut=lanes(target)
    den=s.Poly(ds.as_expr()**(max_degree+1)*dt.as_expr(),z,domain=s.QQ)
    if den.degree()>CAPS['identity_degree']:return dict(status='unavailable',reason='identity degree cap',caps=CAPS)
    columns=[];words=[];seen=set()
    for j,u in enumerate(us):
        f=u.as_expr()/ds.as_expr()
        for k in range(max_shift+1):
            g=f
            for d in range(max_degree+1):
                g=s.cancel(g);key=str(g)
                if g!=0 and key not in seen:
                    seen.add(key);columns.append(s.Poly(s.cancel(g*den.as_expr()),z,domain=s.QQ));words.append((j,k,d))
                g=z*s.diff(g,z)
            f=s.cancel((f-s.cancel(f).subs(z,0))/z)
    if len(columns)>64:raise ArithmeticError('operator column bound')
    operator_count=len(columns)
    columns += [den.mul(s.Poly(z**e,z,domain=s.QQ)) for e in range(residual_degree+1)]
    rhs=[s.Poly(s.cancel(u.as_expr()*den.as_expr()/dt.as_expr()),z,domain=s.QQ) for u in ut]
    degree=max([int(p.degree()) for p in columns+rhs if not p.is_zero]+[0])
    if degree>CAPS['identity_degree']:return dict(status='unavailable',reason='identity degree cap',caps=CAPS)
    matrix=s.Matrix([[p.nth(i) for p in columns] for i in range(degree+1)])
    operators=[];residuals=[]
    for r,p in enumerate(rhs):
        try:answer,params=matrix.gauss_jordan_solve(s.Matrix([p.nth(i) for i in range(degree+1)]))
        except ValueError:return dict(status='unavailable',reason='target outside declared finite operator-plus-residual basis',failed_lane=r,caps=CAPS)
        answer=answer.xreplace({v:0 for v in params})
        operators.append([dict(source_lane=j,shift=k,degree=d,coefficient=str(c)) for (j,k,d),c in zip(words,answer[:operator_count]) if c])
        residuals.append(wire(poly(list(answer[operator_count:]),z)))
    support=[-1 if all(s.Rational(c)==0 for c in e) else max(i for i,c in enumerate(e) if s.Rational(c)!=0) for e in residuals]
    thresholds=[d+1 for d in support];n=max(thresholds);minimum=max([4*d+r+1 for r,d in enumerate(support) if d>=0]+[0])
    boundary=dict(classification='DATA; finite correction, not source-derived',lane_thresholds=thresholds,lane_cutoff=n,
                  safe_local_cutoff=4*n,minimal_local_cutoff=minimum,
                  values=[e+['0']*(n-len(e)) if n else [] for e in residuals],
                  minimality='Cutoffs are minimal for these printed residuals; no optimality over other operators is asserted.')
    # A zero polynomial is represented [0], while its empty boundary has N=0.
    if n:
        boundary['values']=[e[:n]+['0']*max(0,n-len(e)) for e in residuals]
    cert=dict(schema=SCHEMA,record_id='SUT01:tail:A%06d:A%06d:k%d:d%d:e%d:v1'%(source['id'],target['id'],max_shift,max_degree,residual_degree),
              author='Komorebi P.',scope=SCOPE,source_identity='CONDITIONAL',models_sha256=MODEL_SHA,
              index_scope='Aligned local index; original offsets are metadata, not absolute-index shifts.',
              source=binding(source),target=binding(target),basis=dict(max_shift=max_shift,max_degree=max_degree,residual_degree=residual_degree,nonzero_distinct_operator_columns=operator_count),
              source_lanes=dict(denominator=wire(ds),numerators=[wire(u) for u in us]),
              target_lanes=dict(denominator=wire(dt),numerators=[wire(u) for u in ut]),operators=operators,residuals=residuals,boundary=boundary,
              identity='B_r - sum c*theta^d*S^k*A_j = E_r in Q(z); E_r is the printed polynomial residual.',
              interpretation='The source-only operator is exact for lane m>=N. At earlier indices the printed DATA correction is required; it is not a source-only full-index construction.')
    costs(cert)
    return dict(status='constructed',certificate=cert)

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--models',type=Path,required=True);ap.add_argument('--source',type=int,required=True);ap.add_argument('--target',type=int,required=True);ap.add_argument('--output',type=Path,required=True)
    ap.add_argument('--max-shift',type=int,default=3);ap.add_argument('--max-degree',type=int,default=3);ap.add_argument('--residual-degree',type=int,default=8);a=ap.parse_args()
    guard_output(a.output)
    models=read_models(a.models);out=construct(models[a.source],models[a.target],a.max_shift,a.max_degree,a.residual_degree)
    a.output.parent.mkdir(parents=True,exist_ok=True)
    with a.output.open('x',encoding='utf-8') as f:f.write(json.dumps(out,indent=2)+'\n')
    print(out['status'])
if __name__=='__main__':main()
