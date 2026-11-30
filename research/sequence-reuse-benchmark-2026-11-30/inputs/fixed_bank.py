"""Author Komorebi P. Recount the frozen 56-operator library on full canonical models.
Completeness: any equality must survive all guarded evaluations; every candidate then gets exact cross-product.
"""
import sys, pathlib, gzip, json, collections, time, math
R=pathlib.Path('/mnt/data/r2work');C=R/'programs/Komorebi_Round2_Coverage_Census_v2';O=R/'programs/Komorebi_Round2_Operator_Calculus';sys.path.insert(0,str(C/'src'));from dyadic import mul,split,trim
B=R/'bridge';st=time.monotonic();D=collections.defaultdict(list);A={}
for r in map(json.loads,gzip.open(B/'rational_models.jsonl.gz','rt')):
 k=r['canonical_object_id'];D[k].append(r['id']);p,q=tuple(r['p']),tuple(r['q']);assert A.setdefault(k,(p,q))==(p,q)
assert len(D)==40989 and sum(map(len,D.values()))==41013

def ev(a,x,m):
 v=0
 for c in reversed(a):v=(v*x+c)%m
 return v

def add(a,b,c=1,d=1):return trim([c*(a[i] if i<len(a) else 0)+d*(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))])
# Rational series shifts: P-x^0 a0 Q - x a1 Q ... divided by x^k; rational coefficients cleared exactly
from fractions import Fraction as F
def shift(p,q,k):
 t=[]
 for j in range(k):t.append(F((p[j] if j<len(p) else 0)-sum(q[i]*t[j-i] for i in range(1,min(j+1,len(q)))),q[0]))
 den=math.lcm(*(x.denominator for x in t));u=add([den*x for x in p],mul([int(den*x) for x in t],list(q)),1,-1);assert not any(u[:k]);return trim(u[k:]),[den*x for x in q]
# old model mapping exactly and old pair mask
oldaliases={};oldnum=collections.Counter();label_to_id={i:k for k,L in D.items() for i in L}
for r in map(json.loads,(O/'data/formulas.jsonl').open()):
 k=label_to_id[int(r['aliases'][0]['original_id'][1:])];p,q=A[k];assert mul(list(p),r['q'])==mul(list(q),r['p']);assert all(label_to_id[int(a['original_id'][1:])]==k for a in r['aliases']);oldaliases[r['id']]=k;oldnum[k]+=len(r['aliases'])
assert len(oldnum)==40693 and sum(oldnum.values())==40717
old=collections.defaultdict(set)
for f in ['data/transfers.jsonl','specialized/advance_transfers.jsonl','specialized/phase_transfers.jsonl']:
 for r in map(json.loads,(O/f).open()):old[oldaliases[r['source']],oldaliases[r['target']]].update(r['classes'])
ops=[]
for a in range(-2,3):
 for b in range(-2,3):
  if a or b:ops.append(('F',trim([a,b]),[1]))
for a in (-2,-1,1,2):
 for c in (-2,-1,0,1,2):ops.append(('R',[a],trim([1,-c])))
# 44 class-specific filters; four overlap, hence 40 unique
ph=[('P',(1,0),[1],[1]),('P',(0,1),[1],[1]),('P',(1,1),[1],[1]),('P',(1,-1),[1],[1]),('M',(1,0),[1,-1],[1]),('M',(0,1),[1,-1],[1]),('M',(1,0),[1],[1,-1]),('M',(0,1),[1],[1,-1])]
# same evaluation z for filter, shift, and phase, using z=t^2 and guard at ±t.
pts=[]
for m,t in [(1000000007,71239+i*1217) for i in range(24)]+[(1000000009,31579+i*719) for i in range(24)]:
 z=t*t%m
 if z in (0,1,m-1):continue
 if all(ev(q,t,m)*ev(q,-t,m)*ev(q,z,m)%m for p,q in A.values()) and all(ev(v,z,m) for _,u,v in ops):pts.append((m,t,z))
 if len(pts)==2:break
assert len(pts)==2
ix=collections.defaultdict(list);sigs={};full={};checks=0;rej=0;witnesses=collections.Counter();found=collections.defaultdict(set)
for k,(p,q) in A.items():
 s=tuple(ev(p,z,m)*pow(ev(q,z,m),-1,m)%m for m,t,z in pts);sigs[k]=s;ix[s].append(k)
fs=[(cl,u,v,tuple(ev(u,z,m)*pow(ev(v,z,m),-1,m)%m for m,t,z in pts)) for cl,u,v in ops]

def attempt(k,fp,cl,get):
 global checks,rej
 hits=ix.get(fp,[])
 if not hits:return
 p,q=get()
 for j in hits:
  checks+=1;r,s=A[j]
  if mul(p,list(s))==mul(q,list(r)):found[k,j].add(cl);witnesses[cl]+=1
  else:rej+=1
for n,(k,(p0,q0)) in enumerate(A.items()):
 p,q=list(p0),list(q0);s=sigs[k]
 for cl,u,v,h in fs:
  fp=tuple(a*b%m for a,b,(m,t,z) in zip(s,h,pts));attempt(k,fp,cl,lambda:(mul(p,u),mul(q,v)))
 for i in (1,2):
  pp,qq=shift(p,q,i)
  for c in (-2,-1,1,2):
   fp=tuple(c*ev(pp,z,m)*pow(ev(qq,z,m),-1,m)%m for m,t,z in pts);attempt(k,fp,'G',lambda:([c*a for a in pp],qq))
 phases=[]
 for m,t,z in pts:
  at=ev(p,t,m)*pow(ev(q,t,m),-1,m)%m;bt=ev(p,-t,m)*pow(ev(q,-t,m),-1,m)%m;phases.append(((at+bt)*pow(2,-1,m)%m,(at-bt)*pow(2*t,-1,m)%m))
 parts=None
 def getphase(a,b,u,v):
  global parts
  if parts is None:parts=split(p,q)
  e,o,d=parts;return mul(add(e,o,a,b),u),mul(d,v)
 for cl,(a,b),u,v in ph:
  fp=tuple((a*e+b*o)*ev(u,z,m)*pow(ev(v,z,m),-1,m)%m for (e,o),(m,t,z) in zip(phases,pts));attempt(k,fp,cl,lambda:getphase(a,b,u,v))
 if n%10000==0:print('fixed',n,checks,len(found),time.monotonic()-st,flush=True)
# exact old subgraph, not inferred counts
assert {k:v for k,v in found.items() if k[0] in oldnum and k[1] in oldnum}==old
counts=collections.Counter();masks=collections.defaultdict(collections.Counter);oldcount=collections.Counter()
with gzip.open(B/'fixed_bank_pairs.jsonl.gz','wt') as out:
 for (a,b),cl in sorted(found.items()):
  x=len(D[a])*len(D[b])-(len(D[a]) if a==b else 0);rec={'source':a,'target':b,'classes':sorted(cl),'label_nonself':x,'canonical_distinct':a!=b};out.write(json.dumps(rec,separators=(',',':'))+'\n');v={'canonical_all':1,'canonical_distinct':int(a!=b),'label_nonself':x};counts.update(v);masks[''.join(sorted(cl))].update(v)
  if (a,b) in old:oldcount.update({'canonical_all':1,'canonical_distinct':int(a!=b),'label_nonself':oldnum[a]*oldnum[b]-(oldnum[a] if a==b else 0)})
result={'full':dict(counts),'old':dict(oldcount),'delta':{k:counts[k]-oldcount[k] for k in counts},'masks':{k:dict(v) for k,v in masks.items()},'exact_crossproducts':checks,'rejected':rej,'class_witness_counts':dict(witnesses),'old_subgraph_exact_match':True,'old_model_bindings':len(oldaliases),'points':pts,'elapsed':time.monotonic()-st}
print('FIXED RESULT',result,flush=True);(B/'fixed_bank.json').write_text(json.dumps(result,indent=2))
