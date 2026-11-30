"""SRB-01 target-independent signed-advance encoder. Komorebi P.

Discovery arithmetic is separate from check_reuse.py. No target-fitted filters,
floating arithmetic, corpus lookup in decoding or dependency installation.
"""
from fractions import Fraction as F
import hashlib,json,math
SCHEMA='SRB01-bundle-v1';SHA='6ddf5cced9392db4fcda6f550727dff113cb94fbd7d84fdc926dce00319fd7a8'
INDEX='Aligned local indices n>=0 over Q; archived offsets retained as metadata; source identities CONDITIONAL.'
def canonical(obj):return json.dumps(obj,sort_keys=True,separators=(',',':'),ensure_ascii=False).encode('utf-8')
def model_sha(m):return hashlib.sha256(canonical(m)).hexdigest()
def require(ok,reason):
 if not ok:raise ValueError(reason)
def trim(a):
 a=list(a) or [F(0)]
 while len(a)>1 and a[-1]==0:a.pop()
 require(len(a)<=65,'polynomial degree cap')
 require(all(F(v).numerator.bit_length()<=8192 and F(v).denominator.bit_length()<=8192 for v in a),'rational bit cap')
 return a
def mul(a,b):
 require(len(a)+len(b)-2<=64,'product degree cap');out=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):out[i+j]+=x*y
 return trim(out)
def sub(a,b):return trim([(a[i] if i<len(a) else 0)-(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))])
def divide(a,b):
 a=trim(list(map(F,a)));b=trim(list(map(F,b)));require(any(b),'zero polynomial divisor');out=[F(0)]*max(1,len(a)-len(b)+1)
 while any(a) and len(a)>=len(b):
  j=len(a)-len(b);v=a[-1]/b[-1];out[j]+=v;a=sub(a,[F(0)]*j+[v*x for x in b])
 return trim(out),trim(a)
def normalized(p,q):
 p=trim(list(map(F,p)));q=trim(list(map(F,q)));require(q[0]!=0,'denominator at zero')
 if not any(p):return [F(0)],[F(1)]
 a,b=p,q
 while any(b):_,r=divide(a,b);a,b=b,r
 g=[x/a[-1] for x in a];p,r=divide(p,g);require(not any(r),'numerator division');q,r=divide(q,g);require(not any(r),'denominator division');unit=q[0]
 return trim([x/unit for x in p]),trim([x/unit for x in q])
def advance_raw(model,op):
 p=list(map(int,model['p']));q=list(map(int,model['q']));k=op['shift'];c=int(op['gain']);require(k in [1,2] and c in [-2,-1,1,2],'frozen word')
 terms=[]
 for n in range(k):terms.append(F((p[n] if n<len(p) else 0)-sum(q[j]*terms[n-j] for j in range(1,min(n,len(q)-1)+1)),q[0]))
 scale=math.lcm(*(v.denominator for v in terms));prefix=[int(scale*v) for v in terms];numerator=sub([scale*x for x in p],mul(prefix,q));require(not any(numerator[:k]),'shift prefix')
 return trim([c*x for x in numerator[k:]]),trim([scale*x for x in q])
def find_matches(task,models,bank):
 source,target=models[task['source']],models[task['target']];p=list(map(int,target['p']));q=list(map(int,target['q']));found=[];refused=[];tested=0
 for oid,op in bank.items():
  try:
   a,b=advance_raw(source,op);tested+=1
   if mul(a,q)==mul(b,p):found.append(oid)
  except (ValueError,ArithmeticError) as error:refused.append(dict(operator=oid,reason=str(error)))
 return dict(task_id=task['id'],source=task['source'],target=task['target'],matches=found,checked_ops=tested,refused=refused,status='matched' if found else 'unavailable' if refused else 'no-match-in-frozen-eight')
def rational_wire(a):return [str(F(x)) for x in trim(a)]
def bank_entry(source,target,op):
 p,q=advance_raw(source,op);p,q=normalized(p,q);h,r=divide(list(map(F,target['q'])),q);require(not any(r),'restoration division')
 require(mul(h,p)==trim(list(map(F,target['p']))) and mul(h,q)==trim(list(map(F,target['q']))),'raw restoration')
 return dict(kind='advance',sha256=model_sha(target),source=source['id'],operator=op['id'],offset=target['offset'],p_length=len(target['p']),q_length=len(target['q']),restorer=rational_wire(h))
def encode(tasks,models,common,support,bank,match_rows,diagnostics=None):
 sources={};targets={};by_target={}
 for t in tasks:by_target.setdefault(t['target'],[]).append(t)
 for tid in sorted(by_target):
  target=models[tid];literal=dict(kind='literal',sha256=model_sha(target),model=target)
  def increment(e):return len(canonical({**targets,tid:e}))-len(canonical(targets))
  choices=[(increment(literal),0,'','',literal,None)]
  available={**common,**sources}
  if tid in available:
   ref=dict(kind='source',sha256=model_sha(target),source=tid);choices.append((increment(ref),1,tid,'',ref,None))
  for task in by_target[tid]:
   sid=task['source'];source=models[sid]
   for oid in match_rows[task['id']]['matches']:
    try:e=bank_entry(source,target,bank[oid])
    except (ValueError,ArithmeticError) as error:
     if diagnostics is not None:diagnostics.append(dict(kind='restoration-unavailable',source=sid,target=tid,operator=oid,reason=str(error)))
     continue # The literal record remains and its cost is charged.
    charge=0 if sid in available else len(canonical({**sources,sid:source}))-len(canonical(sources))
    choices.append((increment(e)+charge,2,sid,oid,e,source if sid not in available else None))
  chosen=min(choices,key=lambda x:x[:4]);targets[tid]=chosen[4]
  if chosen[5] is not None:sources[chosen[5]['id']]=chosen[5]
 return dict(schema=SCHEMA,author='Komorebi P.',profile='bank',dataset_sha256=SHA,index_scope=INDEX,support=support,tasks=[{k:t[k] for k in ['id','source','target']} for t in tasks],sources=sources,bank=bank,targets=targets)
