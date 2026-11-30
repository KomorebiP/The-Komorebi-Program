"""SRB-01 deterministic selection. No operator evaluation or cost computation.

Production quotas are fixed by INTERFACE.md. Pure fixture helpers accept smaller
quotas for tests. The blind path never accepts a bank ledger argument. Only the
separate calibration path reads class-G historical outcomes.
"""
import argparse,collections,datetime,gzip,hashlib,json,re,sys,time
from pathlib import Path

MODEL_SHA='6ddf5cced9392db4fcda6f550727dff113cb94fbd7d84fdc926dce00319fd7a8'
BANK_SHA='bcf7919fe10fb04cd5e117ee6060e1fd8cfd5a3b333eafeb4c7c3f219f741937'
INTEGER=re.compile(r'-?(0|[1-9][0-9]*)\Z')
TRAINING_SOURCES=64
HELDOUT_SOURCES=256
CALIBRATION_TASKS=8

def digest(text):return hashlib.sha256(text.encode('utf-8')).hexdigest()
def canonical(value):return json.dumps(value,sort_keys=True,separators=(',',':'),ensure_ascii=False).encode('utf-8')
def bucket(canonical_id):return int(digest('SRB01:split:v1|'+canonical_id),16)%4
def order_key(canonical_id):return digest('SRB01:order:v1|'+canonical_id)
def label(i):return 'A%06d'%i

def eligible(row):
    for values in (row.get('p'),row.get('q')):
        if not isinstance(values,list) or not 1<=len(values)<=17:return False
        for value in values:
            if type(value) not in (int,str):return False
            value=str(value)
            if len(value.lstrip('-'))>64 or not INTEGER.fullmatch(value):return False
    return int(row['q'][0])!=0

def prepare_population(rows):
    """Choose min-label representative BEFORE raw eligibility; keep metadata apart."""
    aliases=collections.defaultdict(list);labels=set()
    for row in rows:
        i,h=row['id'],row['canonical_object_id']
        if type(i) is not int or not 0<=i<1000000 or i in labels:raise ValueError('unique six-digit integer archive IDs required')
        if not isinstance(h,str) or not h or type(row['offset']) is not int or abs(row['offset'])>2**53-1:raise ValueError('canonical ID/safe integer offset required')
        labels.add(i);aliases[h].append(row)
    out={}
    for h,group in aliases.items():
        representative=min(group,key=lambda r:r['id'])
        if not eligible(representative):continue
        model=dict(id=label(representative['id']),offset=representative['offset'],p=list(map(str,representative['p'])),q=list(map(str,representative['q'])))
        out[h]=dict(canonical_id=h,model=model,bucket=bucket(h),order=order_key(h),q_key=tuple(model['q']),aliases=sorted(r['id'] for r in group))
    return out

def select_bucket(population,which,quota,split_name):
    if type(quota) is not int or quota<1:raise ValueError('positive source quota required')
    ordered=sorted((r for r in population.values() if r['bucket']==which),key=lambda r:(r['order'],r['canonical_id']))
    groups=collections.defaultdict(list)
    for row in ordered:groups[row['q_key']].append(row)
    qualified=[r for r in ordered if len(groups[r['q_key']])>=2]
    if len(qualified)<quota:raise ValueError('bucket%d requires%d qualifying sources; only%d available'%(which,quota,len(qualified)))
    if len(groups)<2:raise ValueError('bucket%d has no different-Q target'%which)
    position={r['canonical_id']:i for i,r in enumerate(ordered)};tasks=[]
    for source in qualified[:quota]:
        peers=groups[source['q_key']];j=next(i for i,r in enumerate(peers) if r['canonical_id']==source['canonical_id']);same=peers[(j+1)%len(peers)]
        start=position[source['canonical_id']]
        cross=next(ordered[(start+step)%len(ordered)] for step in range(1,len(ordered)) if ordered[(start+step)%len(ordered)]['q_key']!=source['q_key'])
        for stratum,target in [('same-denominator',same),('cross-denominator',cross)]:
            tasks.append(dict(id='SRB01:task:%s:%04d'%(split_name,len(tasks)+1),source=source['model']['id'],target=target['model']['id'],stratum=stratum))
    return tasks

def select_blind(population,training_sources=TRAINING_SOURCES,heldout_sources=HELDOUT_SOURCES):
    return dict(training=select_bucket(population,0,training_sources,'training'),heldout=select_bucket(population,1,heldout_sources,'heldout'))

def select_calibration(population,edges,count=CALIBRATION_TASKS):
    if type(count) is not int or count<1:raise ValueError('positive calibration quota required')
    choices=set()
    for edge in edges:
        source,target=edge['source'],edge['target']
        if 'G' not in edge['classes'] or source==target or source not in population or target not in population:continue
        if population[source]['bucket'] not in (2,3) or population[target]['bucket'] not in (2,3):continue
        choices.add((source,target))
    ordered=sorted(choices,key=lambda pair:(digest('SRB01:calibration:v1|'+pair[0]+'|'+pair[1]),pair))
    if len(ordered)<count:raise ValueError('calibration requires%d distinct G edges; only%d available'%(count,len(ordered)))
    tasks=[dict(id='SRB01:task:calibration:%04d'%(i+1),source=population[a]['model']['id'],target=population[b]['model']['id'],stratum='calibration') for i,(a,b) in enumerate(ordered[:count])]
    return tasks,len(ordered)

def model_subset(population,task_groups):
    wanted={task[k] for tasks in task_groups.values() for task in tasks for k in ('source','target')}
    by_label={r['model']['id']:r for r in population.values()}
    return dict(schema='SRB01-model-subset-v1',author='Komorebi P.',dataset_sha256=MODEL_SHA,
                models={i:by_label[i]['model'] for i in sorted(wanted)},canonical_ids={i:by_label[i]['canonical_id'] for i in sorted(wanted)})

def intersections(subset,groups):
    endpoints={name:{t[k] for t in tasks for k in ('source','target')} for name,tasks in groups.items()}
    canonical_sets={name:{subset['canonical_ids'][i] for i in ids} for name,ids in endpoints.items()}
    pairs=[('training','heldout'),('training','calibration'),('heldout','calibration')]
    result={a+'_'+b:dict(labels=len(endpoints[a]&endpoints[b]),canonical_groups=len(canonical_sets[a]&canonical_sets[b])) for a,b in pairs}
    if any(v['labels'] or v['canonical_groups'] for v in result.values()):raise ValueError('endpoint partition leakage')
    return result

def authenticated_bytes(root):
    model_path=root/'inputs/rational-models.jsonl.gz';bank_path=root/'inputs/fixed-bank-pairs.jsonl.gz'
    models=model_path.read_bytes();bank=bank_path.read_bytes()
    if hashlib.sha256(models).hexdigest()!=MODEL_SHA:raise ValueError('model archive SHA256 mismatch')
    if hashlib.sha256(bank).hexdigest()!=BANK_SHA:raise ValueError('historical bank ledger SHA256 mismatch')
    return models,bank

def payloads(model_bytes,bank_bytes):
    rows=[json.loads(line) for line in gzip.decompress(model_bytes).splitlines()];population=prepare_population(rows)
    # Freeze the complete blind lists/digest before the first bank JSON parse.
    blind=select_blind(population);blind_digest=hashlib.sha256(canonical(blind)).hexdigest()
    edges=(json.loads(line) for line in gzip.decompress(bank_bytes).splitlines())
    calibration,candidates=select_calibration(population,edges)
    groups=dict(**blind,calibration=calibration);subset=model_subset(population,groups);overlap=intersections(subset,groups)
    metadata=dict(model_archive_sha256=MODEL_SHA,calibration_ledger_sha256=BANK_SHA,dataset_sha256_definition='SHA256 of the raw compressed rational model archive',split_prefix='SRB01:split:v1|',order_prefix='SRB01:order:v1|',calibration_prefix='SRB01:calibration:v1|',hash_integer_byte_order='big endian',hash_tie_break='canonical ID; then ordered canonical pair for calibration',representative='minimum numeric archive label before eligibility',eligibility='Raw P,Q arrays: degree<=16, coefficient decimal digits<=64, nonempty integer arrays, Q(0)!=0 over Q',source_quotas=dict(training=64,heldout=256),tasks_per_source=2,source_rule='First quota sources in bucket hash order whose literal Q group has another eligible canonical object',target_rules=['next member of literal Q group in circular hash order','first different-Q member after source in complete bucket circular hash order'],blind_selection_sha256=blind_digest,blind_selection_completed_before_bank_parse=True,calibration_candidates=candidates,calibration_scope='Eight smallest calibration hashes of eligible distinct-canonical historical G edges in buckets2/3 only; known positives, not held-out evidence',archive_rows=len(rows),archive_canonical_groups=len({r['canonical_object_id'] for r in rows}),eligible_groups_by_bucket={str(k):sum(r['bucket']==k for r in population.values()) for k in range(4)},source_identity='CONDITIONAL',historical_scope='New codec holdout, not historically unseen data; no operator outcomes or costs are used for blind selection')
    tasks=dict(schema='SRB01-tasks-v1',author='Komorebi P.',dataset_sha256=MODEL_SHA,selection=metadata,**groups)
    return tasks,subset,overlap

def write_new(path,payload):
    raw=(json.dumps(payload,indent=2,sort_keys=True,ensure_ascii=False)+'\n').encode('utf-8');path.parent.mkdir(parents=True,exist_ok=True)
    with path.open('xb') as f:f.write(raw)
    return dict(path=path.as_posix(),bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest())

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--root',type=Path,default=Path(__file__).resolve().parents[1]);ap.add_argument('--output',type=Path,required=True);a=ap.parse_args()
    root=a.root.resolve();paths=[root/'data/tasks.json',root/'data/models.json',a.output.resolve()]
    if (root/'MANIFEST_SHA256.json').is_file():raise ValueError('preserve sealed packet; select in a new workspace')
    if len(set(paths))!=3 or any(p.exists() for p in paths):raise FileExistsError('preserve existing tasks/models/receipt; no outputs may already exist')
    start=time.monotonic();model_bytes,bank_bytes=authenticated_bytes(root);tasks,models,overlap=payloads(model_bytes,bank_bytes)
    counts={k:len(tasks[k]) for k in ('training','heldout','calibration')}
    if counts!=dict(training=128,heldout=512,calibration=8):raise ValueError('fixed quota mismatch; no adaptation permitted')
    task_output=write_new(paths[0],tasks);model_output=write_new(paths[1],models)
    after_models,after_bank=authenticated_bytes(root)
    if after_models!=model_bytes or after_bank!=bank_bytes:raise ValueError('selection input changed during execution')
    receipt=dict(schema='SRB01-selection-receipt-v1',record_id='SRB01:selection-receipt:v1',author='Komorebi P.',status='PASS',created_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),python=sys.version.split()[0],seconds=time.monotonic()-start,inputs_sha256={'inputs/rational-models.jsonl.gz':MODEL_SHA,'inputs/fixed-bank-pairs.jsonl.gz':BANK_SHA,'src/select_tasks.py':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'INTERFACE.md':hashlib.sha256((root/'INTERFACE.md').read_bytes()).hexdigest()},inputs_unchanged=True,counts=counts,strata={name:dict(collections.Counter(t['stratum'] for t in tasks[name])) for name in counts},unique_models=len(models['models']),partition_intersections=overlap,blind_selection_sha256=tasks['selection']['blind_selection_sha256'],outputs={'tasks':dict(task_output,path='data/tasks.json'),'models':dict(model_output,path='data/models.json')},bank_evaluation_executed=False,known_positive_scope='Only the eight calibration tasks use the historical G-class ledger; no new matches or costs computed',source_identity='CONDITIONAL')
    result=write_new(paths[2],receipt);print(json.dumps(dict(status='PASS',counts=counts,unique_models=receipt['unique_models'],partition_intersections=overlap,receipt_sha256=result['sha256'],tasks_sha256=task_output['sha256'],models_sha256=model_output['sha256'])))
if __name__=='__main__':main()
