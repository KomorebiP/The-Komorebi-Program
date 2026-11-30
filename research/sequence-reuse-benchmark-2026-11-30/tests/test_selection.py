import hashlib,json,random,sys,tempfile,unittest
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
import select_tasks as s

def canonical_names(which,count):
    result=[];i=0
    while len(result)<count:
        h='fixture-canonical-%d'%i
        if int(hashlib.sha256(('SRB01:split:v1|'+h).encode()).hexdigest(),16)%4==which:result.append(h)
        i+=1
    return sorted(result,key=lambda h:hashlib.sha256(('SRB01:order:v1|'+h).encode()).hexdigest())
def fixture():
    rows=[];ordered={};next_id=1
    for b in range(4):
        names=canonical_names(b,6);ordered[b]=names
        for i,h in enumerate(names):
            # Known ordered shape: A,B,A,C,B,A. In particular the last A
            # must wrap to first A (same Q), then skip it to B (cross Q).
            q=[1,-1] if i in (0,2,5) else [1,-2] if i in (1,4) else [2,-1]
            rows.append(dict(id=next_id,offset=next_id-20,p=[next_id],q=q,canonical_object_id=h));next_id+=1
    return rows,ordered

class SelectionTests(unittest.TestCase):
    def test_alias_minimum_and_eligibility_are_before_selection(self):
        rows=[dict(id=8,offset=13,p=[3,0],q=[2,-2,0],canonical_object_id='aliases'),dict(id=3,offset=-7,p=[3,0],q=[2,-2,0],canonical_object_id='aliases'),dict(id=10,offset=0,p=[1],q=[1]+[0]*17,canonical_object_id='ineligible-min'),dict(id=11,offset=0,p=[1],q=[1],canonical_object_id='ineligible-min')]
        pop=s.prepare_population(rows);self.assertNotIn('ineligible-min',pop)
        row=pop['aliases'];self.assertEqual(row['aliases'],[3,8]);self.assertEqual(row['model'],dict(id='A000003',offset=-7,p=['3','0'],q=['2','-2','0']))
        self.assertEqual(row['bucket'],int(hashlib.sha256(b'SRB01:split:v1|aliases').hexdigest(),16)%4)
        self.assertTrue(s.eligible(dict(p=['9'*64],q=[2])));self.assertFalse(s.eligible(dict(p=['9'*65],q=[1])))
        self.assertFalse(s.eligible(dict(p=[1],q=[0,1])));self.assertFalse(s.eligible(dict(p=[True],q=[1])))
    def test_source_quota_alternation_and_exact_circular_successors(self):
        rows,names=fixture();pop=s.prepare_population(rows);tasks=s.select_blind(pop,5,5)
        for bucket,name in [(0,'training'),(1,'heldout')]:
            self.assertEqual(len(tasks[name]),10);lookup={r['model']['id']:r for r in pop.values()}
            self.assertEqual([t['stratum'] for t in tasks[name]],['same-denominator','cross-denominator']*5)
            for same,cross in zip(tasks[name][::2],tasks[name][1::2]):
                self.assertEqual(same['source'],cross['source']);a,b,c=map(lookup.get,[same['source'],same['target'],cross['target']])
                self.assertEqual(a['q_key'],b['q_key']);self.assertNotEqual(a['q_key'],c['q_key']);self.assertEqual({a['bucket'],b['bucket'],c['bucket']},{bucket});self.assertNotEqual(a['canonical_id'],b['canonical_id'])
            last=pop[names[bucket][5]]['model']['id'];chosen=[t for t in tasks[name] if t['source']==last]
            self.assertEqual([t['target'] for t in chosen],[pop[names[bucket][0]]['model']['id'],pop[names[bucket][1]]['model']['id']])
    def test_quotas_and_missing_cross_group_fail_without_adaptation(self):
        rows,names=fixture();pop=s.prepare_population(rows)
        with self.assertRaisesRegex(ValueError,'requires6'):s.select_blind(pop,6,1)
        same_q={h:{**r,'q_key':('1','-1')} for h,r in pop.items()}
        with self.assertRaisesRegex(ValueError,'different-Q'):s.select_blind(same_q,1,1)
        with self.assertRaisesRegex(ValueError,'calibration requires8'):s.select_calibration(pop,[],8)
    def test_calibration_is_separate_reserved_g_edges_and_hash_ranked(self):
        rows,names=fixture();pop=s.prepare_population(rows);before=s.select_blind(pop,2,3)
        reserved=names[2]+names[3];edges=[dict(source=a,target=b,classes=['G']) for a in reserved for b in reserved if a!=b]
        edges += [dict(source=names[0][0],target=names[1][0],classes=['G']),dict(source=reserved[0],target=reserved[0],classes=['G']),dict(source=reserved[0],target=reserved[1],classes=['F'])]
        chosen,count=s.select_calibration(pop,edges,8);self.assertEqual(count,12*11)
        expected=sorted([(a,b) for a in reserved for b in reserved if a!=b],key=lambda v:hashlib.sha256(('SRB01:calibration:v1|'+v[0]+'|'+v[1]).encode()).hexdigest())[:8]
        self.assertEqual([(t['source'],t['target']) for t in chosen],[(pop[a]['model']['id'],pop[b]['model']['id']) for a,b in expected])
        self.assertEqual(before,s.select_blind(pop,2,3));self.assertEqual(chosen,s.select_calibration(pop,list(reversed(edges)),8)[0])
        groups=dict(**before,calibration=chosen);subset=s.model_subset(pop,groups)
        self.assertTrue(all(v==dict(labels=0,canonical_groups=0) for v in s.intersections(subset,groups).values()))
    def test_permuting_archive_rows_preserves_selection_and_subset(self):
        rows,names=fixture();pop=s.prepare_population(rows);first=s.select_blind(pop,3,4)
        shuffled=rows[:];random.Random(3101).shuffle(shuffled);second_pop=s.prepare_population(shuffled);second=s.select_blind(second_pop,3,4)
        self.assertEqual(first,second);self.assertEqual(s.canonical(s.model_subset(pop,first)),s.canonical(s.model_subset(second_pop,second)))
    def test_wire_subset_is_exact_and_metadata_is_separate(self):
        rows,names=fixture();rows[0]['p']=['9007199254740993123456789',0];pop=s.prepare_population(rows);groups=s.select_blind(pop,5,5);subset=s.model_subset(pop,groups)
        wanted={t[k] for tasks in groups.values() for t in tasks for k in ('source','target')};self.assertEqual(set(subset['models']),wanted);self.assertEqual(set(subset['canonical_ids']),wanted)
        for model in subset['models'].values():self.assertEqual(set(model),{'id','offset','p','q'})
        self.assertEqual(subset['models']['A000001']['p'],['9007199254740993123456789','0'])
        self.assertEqual(json.loads(s.canonical(subset)),subset)
    def test_authentication_precedes_parsing_and_outputs_never_overwrite(self):
        with tempfile.TemporaryDirectory() as d:
            root=Path(d);(root/'inputs').mkdir();(root/'inputs/rational-models.jsonl.gz').write_bytes(b'not gzip');(root/'inputs/fixed-bank-pairs.jsonl.gz').write_bytes(b'not gzip')
            with self.assertRaisesRegex(ValueError,'model archive SHA256'):s.authenticated_bytes(root)
            p=root/'data/out.json';s.write_new(p,{'value':1});before=p.read_bytes()
            with self.assertRaises(FileExistsError):s.write_new(p,{'value':2})
            self.assertEqual(p.read_bytes(),before)
if __name__=='__main__':unittest.main()
