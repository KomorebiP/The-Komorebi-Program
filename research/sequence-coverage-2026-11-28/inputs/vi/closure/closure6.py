# Author: Komorebi P.
"""Recovered-anchor, source-conditional exact dependency closure.

Discovery: python closure6.py discover --source PATH --recovered DIR --previous V_DIR
Replay:    python closure6.py verify --source ../source_excerpt.sqlite
The inherited constructions are explicit premises, not inferred from fixtures.
"""
from pathlib import Path
import sys,json,sqlite3,hashlib,time,re,signal,argparse,math
from collections import Counter
from fractions import Fraction as F

ROOT=Path(__file__).resolve().parent
SUPPORT=ROOT.parent/'support_v5'
sys.path.insert(0,str(SUPPORT/'closure/legacy'))
import closure4 as L
import common4 as C4
import audit4 as V4
A=L.A
QUAR={114969,227528,356036}
CATCH=L.CATCH+(RuntimeError,)
PREVIOUS_FILES=[('arithmetic','anchor_models.json'),('digits','anchor_models.json'),('digits','admissions.json'),('arrays','admissions.json'),('arrays_extended','admissions.json'),('series','all_admissions.json'),('real','admissions.json'),('recurrences','dependencies.json'),('recurrences','admissions.json'),('closure','dependencies.json'),('closure','admissions.json')]
SUPPLEMENTAL=[('anchors','anchor_models.json'),('squares','admissions.json'),('graphs','admissions.json')]

class Engine(L.Engine):
    def _ref(self,i,n):
        if i not in self.models:return super()._ref(i,n)
        m=self.models[i];k=n-m['offset'];require(k>=0,'anchor domain')
        if i in self.fixture and k<len(self.fixture[i]):return F(self.fixture[i][k])
        if m['type']=='arithmetic_seed_v5':
            sys.path.insert(0,str(SUPPORT/'arithmetic'));import seeds5
            return A.budget(F(seeds5.value(m['op'],n)))
        if m['type']=='quadratic_floor_expression':
            sys.path.insert(0,str(SUPPORT/'real'));import real5
            try:return A.budget(F(real5.evaluate(m,n)))
            except real5.P.Reject as ex:raise C4.Reject(str(ex)) from ex
        if m['type']=='digit_statistic':
            sys.path.insert(0,str(SUPPORT/'digits'));import digits5
            return A.budget(F(digits5.eval_statistic(m,n)))
        if m['type']=='residue_causal_recurrence':
            if n<m['tail_start']:return F(m['initial'][k])
            b=m['branches'][m['residue_to_branch'][n%m['cover_modulus']]]
            require((n-b['shift'])%b['modulus']==0,'residue branch index')
            t=(n-b['shift'])//b['modulus'];require(t>=b['parameter_start'],'residue branch domain')
            def ref(j,h):
                require(j!=i or m['offset']<=h<n,'causal residue execution')
                return self.ref(j,h)
            z=A.ev(b['dag'],{'n':t},ref);require(F(z).denominator==1,'residue integrality');return A.budget(F(z))
        if m['type']=='named_anchor_v6':
            sys.path.insert(0,str(ROOT.parent/'anchors'));import anchor_models6
            return A.budget(F(anchor_models6.value(m,n)))
        if m['type']=='permutation_orbit_v6':
            sys.path.insert(0,str(ROOT.parent/'graphs'));import orbit6
            return A.budget(F(orbit6.value(m,n)))
        return super()._ref(i,n)

def canonical(x):return json.dumps(x,sort_keys=True,separators=(',',':'))
def dump(name,x):(ROOT/name).write_text(canonical(x)+'\n')
def load(name):return json.loads((ROOT/name).read_text())
def sha(p):
    with open(p,'rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def ro(path):return sqlite3.connect('file:'+str(Path(path).resolve())+'?mode=ro',uri=True)
def require(b,msg):
    if not b:raise C4.Reject(msg)

def anchors(c,recovered,base,previous):
    source={i:dict(id=i,name=name,offset=o,terms=[int(x) for x in ts.split(',') if x.strip()],source_sha256=h,keywords=kw) for i,name,o,ts,h,kw in c.execute('select id,name,offset_first,terms,sha256,keywords from sequence') if o is not None}
    M={};V={};P={};stats=Counter();invalid=[]
    def add(i,m,r,origin,require_base=True):
        if (require_base and i not in base) or i in QUAR or i not in source:return
        s=source[i]
        if set(s['keywords'].split(','))&{'fini','full','dead'}:return
        if m.get('offset')!=s['offset']:return
        if 'source_sha256' in r and r['source_sha256']!=s['source_sha256']:raise ValueError(('anchor source mismatch',i))
        if i in M:return
        M[i]=m;V[i]=s['terms'];P[i]={'origin':origin,'record':r};stats[origin]+=1
    u=ro(recovered/'Komorebi_Unified_Audit_2026-11-26/UNIFIED_INDEX.sqlite')
    for rep,i,dom,payload in u.execute("select rep_id,id,domain,payload from representation where kind='rational_OGF' and scope='source_conditional' order by id"):
        d=json.loads(dom);v=json.loads(payload);p,q=[F(x) for x in v['p']],[F(x) for x in v['q']]
        if i not in source or not q or q[0]!=1 or any(x.denominator!=1 for x in p+q):continue
        if d.get('offset')!=source[i]['offset']:continue
        p,q=list(map(int,p)),list(map(int,q))
        if L.gf(p,q,len(source[i]['terms']))!=source[i]['terms']:invalid.append([i,'unified rational source mismatch']);continue
        m=dict(type='ogf',offset=d['offset'],p=p,q=q,integer_total=True)
        if all(x>=0 for x in p) and all(x<=0 for x in q[1:]):
            m['lower']=0
            if p[0]>=1 and len(q)>1 and q[1]<=-1:m['lower']=1
        add(i,m,dict(rep_id=rep,domain=d,payload=v),'unified rational OGF')
    # Expansion II stored exact scalar rational views separately from admission models.
    rd=ro(recovered/'Komorebi_Coverage_Expansion_II_2026-11-26/coverage_delta.sqlite')
    for i,payload in rd.execute('select id,payload from rational_OGF order by id'):
        r=json.loads(payload);p,q=[F(x) for x in r['p']],[F(x) for x in r['q']]
        if not q or q[0]!=1 or any(x.denominator!=1 for x in p+q):continue
        if i not in source or r['offset']!=source[i]['offset']:continue
        p,q=list(map(int,p)),list(map(int,q))
        if L.gf(p,q,len(source[i]['terms']))!=source[i]['terms']:invalid.append([i,'Expansion II scalar mismatch']);continue
        m=dict(type='ogf',offset=r['offset'],p=p,q=q,integer_total=True)
        if all(x>=0 for x in p) and all(x<=0 for x in q[1:]):m['lower']=0
        add(i,m,r,'ExpansionII scalar rational view')
    # Source-bound arithmetic anchors and pilot programs are inherited certificates.
    for r in json.loads((recovered/'Komorebi_Coverage_Pilot_2026-11-26/admissions.json').read_text()):
        add(r['id'],dict(type='pilot',offset=r['offset'],dag=r['dag'],integer_total=True),r,'coverage pilot')
    for stage in ['II','III','IV']:
        d=ro(recovered/f'Komorebi_Coverage_Expansion_{stage}_2026-11-26/coverage_delta.sqlite')
        for i,pay in d.execute('select id,payload from admission order by id'):
            r=json.loads(pay);m={**r['model'],'offset':r['offset']}
            if r['kind'] in ('constant_digits','continued_fraction'):
                m=dict(type='constant',offset=r['offset'],kind=r['kind'],model=r['model'],integer_total=True)
            if 'p' in m and 'q' in m and m.get('type')!='constant':m={**m,'type':'ogf','family':m['type']}
            if r['kind'] in ('restricted_partitions','restricted_compositions','orthant_walk_transfer','king_neighborhood_strip','forbidden_triple_strip','digit_adjacency_transfer','prime_residue_enumeration','digit_balance','digit_runs','digit_neighbor_language','weighted_Pascal_triangle','quadratic_CF_convergent'):
                m['lower']=2 if r['kind']=='prime_residue_enumeration' else 0
            if r['kind']=='von_neumann_cellular_transfer' and m['observable']!='difference':m['lower']=0
            add(i,m,r,'Expansion'+stage)
    for i,(op,o,lo) in A.SEEDS.items():
        if i not in source or source[i]['offset']!=o or i in M:continue
        try:
            require(all(A.seed_eval(op,o+j)==x for j,x in enumerate(source[i]['terms'])),'seed replay')
            add(i,dict(type='seed',op=op,offset=o,lower=lo,integer_total=True),dict(id=i,op=op,offset=o,lower=lo),'independent arithmetic seed')
        except CATCH:invalid.append([i,'arithmetic seed replay failed'])
    for base_dir,cohort,files in [(previous,'ExpansionV',PREVIOUS_FILES),(ROOT.parent,'ExpansionVI',SUPPLEMENTAL)]:
      for folder,filename in files:
        path=base_dir/folder/filename
        if not path.exists():continue
        rr=json.loads(path.read_text())
        if isinstance(rr,dict):rr=list(rr.values())
        for r in rr:
            i=r['id'];m={**r['model'],'offset':r['offset']}
            if 'p' in m and 'q' in m and m.get('type')!='constant':m={**m,'type':'ogf','family':m['type']}
            add(i,m,r,cohort+' '+folder,False)
    print('anchors',len(M),dict(stats),'invalid',invalid,flush=True)
    dump('anchor_receipt.json',dict(count=len(M),origins=dict(stats),invalid=invalid))
    return M,V,P,source

def modelrefs(m):
    yield from L.refs(m)
    if m['type']=='residue_causal_recurrence':
        for b in m['branches']:yield from A.refs(b['dag'])
    if m['type']=='pilot':yield from A.refs(m['dag'])
    if m['type'].startswith('locally_finite'):
        for k in ('head','tail'):
            if k in m:yield from A.refs(m[k])

def source_rows(c,base):
    q="""select f.id,s.name,s.offset_first,s.terms,s.sha256,s.keywords,f.line,f.body
    from formula f join sequence s on s.id=f.id where s.offset_first>=0 and
    (f.body like 'a(n)%=%' or f.body like 'Recurrence: a(n)%' or f.body like '%transform of A%'
    or f.body like 'Partial sums of A%' or f.body like 'First differences of A%') order by f.id,f.line"""
    qs="""select id,name,offset_first,terms,sha256,keywords,NULL,name from sequence where offset_first>=0 and
    (name like 'a(n)%=%' or name like 'Partial sums of A%' or name like 'First differences of A%'
    or name like '%binomial transform of A%' or name like 'Even-indexed terms of A%'
    or name like 'Odd-indexed terms of A%' or name like 'Partial products of A%') order by id"""
    for query in (q,qs):
        for i,name,o,t,h,kw,line,body in c.execute(query):
            if i in base or i in QUAR or set(kw.split(','))&{'fini','full','dead'} or len(body)>900:continue
            if re.search(r'\b(?:conjectur\w*|empirical|guessed)\b',name,re.I):continue
            v=[int(x) for x in t.split(',') if x.strip()]
            if len(v)<5:continue
            yield dict(id=i,name=name,offset=o,terms=v,source_sha256=h,keywords=kw,line=line,source_kind='formula' if line is not None else 'name',source_body=body)

def discover(source,recovered,previous):
    t0=time.time();c=ro(source);base=set(json.loads((ROOT.parent/'baseline_ids.json').read_text()))
    require(len(base)==86174,'baseline count');require(c.execute('select count(*) from sequence').fetchone()[0]==401918,'population')
    require(sha(previous/'coverage_delta.sqlite')=='2defeac8d3706f5c284f16c70d709310f352bf3bee729193e68e546a66fcbaff','Expansion V identity')
    M,V,P,S=anchors(c,recovered,base,previous);E=Engine(M,V);covered=set(base)|set(M);pending=list(source_rows(c,covered))
    out=[];rounds=[];counts=Counter();reject=Counter();used=set();timeouts=[]
    print('candidate declarations',len(pending),flush=True)
    def alarm(signum,frame):raise C4.Reject('per-declaration time budget')
    signal.signal(signal.SIGALRM,alarm)
    for rnd in range(1,16):
        later=[];rr=Counter();new=0
        for j,r in enumerate(pending):
            i=r['id'];o=r['offset'];v=r['terms']
            if i in covered:continue
            try:
                signal.setitimer(signal.ITIMER_REAL,1.5)
                E.ops=0;m=L.candidate(r['source_body'],o,i,v,M,E);dep=set(modelrefs(m));require(i not in dep or m['type']=='recurrence','noncausal self reference');require(dep-{i}<=M.keys(),'missing anchor')
                if m['type']=='transform' and m['op']=='dirichlet_inverse':require(E.ref(m['ref'],1) in (-1,1),'Dirichlet unit')
                M[i]=m;E.reset(i);z=[E.ref(i,o+k) for k in range(len(v))];require(z==v,'source mismatch')
                a={**r,'model':m,'kind':'rational_state_closure' if 'dimension_bound' in m else m['type'],'round':rnd}
                out.append(a);V[i]=v;P[i]={'origin':'ExpansionVI closure','record':a};covered.add(i);used.update(dep-{i});counts[a['kind']]+=1;counts['source_coefficients']+=len(v);new+=1
            except CATCH as ex:
                if i not in covered:M.pop(i,None);E.seq.pop(i,None);E.ogf.pop(i,None)
                key=str(ex) if isinstance(ex,(C4.Reject,L.oldcommon.Reject)) else type(ex).__name__;rr[key]+=1
                if key=='missing anchor':later.append(r)
                if key=='per-declaration time budget':timeouts.append({'id':i,'line':r['line'],'round':rnd})
            finally:signal.setitimer(signal.ITIMER_REAL,0)
            if j and j%5000==0:print('progress',rnd,j,'/',len(pending),'new',new,flush=True)
        rounds.append(dict(round=rnd,new=new,retry=len(later),rejections=dict(rr)));reject.update(rr);pending=later
        print('round',rnd,'new',new,'total',len(out),'retry',len(later),flush=True)
        dump('admissions.json',out)
        if not new:break
    # Include dependency closure of inherited premises, with exact source windows and provenance.
    deps={};newids={r['id'] for r in out};todo=list(used);missing=set()
    while todo:
        i=todo.pop()
        if i in deps or i in newids:continue
        if i not in M:missing.add(i);continue
        deps[i]={**S[i],'model':M[i],'provenance':P[i]}
        todo.extend(j for j in modelrefs(M[i]) if j!=i)
    dump('dependencies.json',deps);dump('pending_missing.json',pending)
    dump('available_anchor_ids.json',sorted(M))
    receipt=dict(status='DISCOVERY_COMPLETED',admitted=len(out),counts=dict(counts),rounds=rounds,dependencies=len(deps),unmaterialized_inherited_dependencies=sorted(missing),rejections=dict(reject),timed_out=timeouts,source_sha256=sha(source),baseline_sha256=sha(ROOT.parent/'baseline_ids.json'),elapsed_seconds=time.time()-t0)
    dump('discovery_receipt.json',receipt);print(canonical(receipt),flush=True)

def verify(source,receipt_path=None):
    t0=time.time();c=ro(source);rows=load('admissions.json');dep=load('dependencies.json')
    base=set(json.loads((ROOT.parent/'baseline_ids.json').read_text()));assert len({r['id'] for r in rows})==len(rows) and not base&{r['id'] for r in rows}
    for r in rows:V4.bindings(c,r)
    for r in dep.values():
        a=c.execute('select name,offset_first,terms,sha256,keywords from sequence where id=?',(r['id'],)).fetchone()
        assert a and (a[0],a[1],[int(x) for x in a[2].split(',') if x.strip()],a[3],a[4])==(r['name'],r['offset'],r['terms'],r['source_sha256'],r['keywords'])
    M={int(i):r['model'] for i,r in dep.items()};fixtures={int(i):r['terms'] for i,r in dep.items()};E=Engine(M,fixtures.copy());IE=V4.Independent(M,fixtures,E)
    count=Counter()
    for j,r in enumerate(rows):
        i=r['id'];v=r['terms'];o=r['offset'];m=r['model'];assert i not in M
        E.ops=0;t=L.candidate(r['source_body'],o,i,v,M,E);assert t==m,(i,'certificate reparse');assert set(modelrefs(m))-{i}<=M.keys(),(i,'dependencies')
        M[i]=m;E.reset(i);z=[E.ref(i,o+k) for k in range(len(v))];assert z==v,(i,'model replay');zz=[IE.ref(i,o+k) for k in range(len(v))];assert zz==v,(i,'independent replay');E.fixture[i]=v
        count['domain_replays']+=1;count['source_coefficients']+=len(v);count['independent_source_coefficients']+=len(v)
        if j and j%500==0:print('verified',j,flush=True)
    receipt=dict(status='PASS',admissions=len(rows),counts=dict(count),elapsed_seconds=time.time()-t0,source_sha256=sha(source),admissions_sha256=sha(ROOT/'admissions.json'),dependencies_sha256=sha(ROOT/'dependencies.json'),interpretation='New construction and finite source assertion verified; inherited models and source identity remain explicit conditional premises.')
    if receipt_path is None:dump('verification_receipt.json',receipt)
    else:Path(receipt_path).write_text(canonical(receipt)+'\n')
    print(canonical(receipt))

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('mode',choices=['discover','verify']);p.add_argument('--source',type=Path,default=ROOT.parent/'source_excerpt.sqlite');p.add_argument('--recovered',type=Path,default=ROOT.parent.parent/'recovered');p.add_argument('--previous',type=Path,default=ROOT.parent.parent/'portable_check/Komorebi_Coverage_Expansion_V_2026-11-26');p.add_argument('--receipt',type=Path);a=p.parse_args()
    (discover(a.source,a.recovered,a.previous) if a.mode=='discover' else verify(a.source,a.receipt))
