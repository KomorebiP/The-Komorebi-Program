"""Independent codec boundary, restoration, cost and mutation controls."""
import copy
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
import check_reuse as c

def model(i,p,q=('1',),offset=0):
    return {'id':'A%06d'%i,'offset':offset,'p':list(p),'q':list(q)}

def support(profile,root=None):
    rows=[]
    for name in c.SUPPORT[profile]:
        data=b'' if root is None else (root/name).read_bytes()
        rows.append({'path':name,'sha256':hashlib.sha256(data).hexdigest(),'bytes':len(data)})
    return rows

def bundle(profile='bank',root=None):
    a=model(1,['1','2','0'],['2','0'],-3)
    b=model(2,['6','6','0'],['3','3','0'],7)
    obj={'schema':'SRB01-bundle-v1','author':'Komorebi P.','profile':profile,'dataset_sha256':c.DATASET_SHA,'index_scope':c.INDEX,'support':support(profile,root),
        'tasks':[{'id':'SRB01:test:001','source':a['id'],'target':b['id']},{'id':'SRB01:test:002','source':a['id'],'target':b['id']}],
        'sources':{a['id']:a} if profile=='bank' else {},'bank':c.frozen_bank() if profile=='bank' else {},'targets':{}}
    if profile=='bank':obj['targets'][b['id']]={'kind':'advance','sha256':c.model_sha(b),'source':a['id'],'operator':'SRB01:G:p2:k1','offset':b['offset'],'p_length':3,'q_length':3,'restorer':['3','3']}
    else:obj['targets'][b['id']]={'kind':'literal','sha256':c.model_sha(b),'model':b}
    return obj,a,b

class ReuseCheckerTests(unittest.TestCase):
    def test_independent_canonical_reduction_and_one_sided_boundary(self):
        self.assertEqual(c.canonical_rational(['2','2'],['4','0','-4']),([F(1,2)],[F(1),F(-1)]))
        self.assertEqual(c.canonical_rational(['0','0'],['2','3']),([F(0)],[F(1)]))
        obj,a,b=bundle();op=obj['bank']['SRB01:G:p2:k1']
        self.assertTrue(c.verify_word(a,b,op))
        self.assertFalse(c.verify_word(a,b,obj['bank']['SRB01:G:p2:k2']))
        self.assertFalse(c.verify_word(a,model(3,['2'],['1','-1']),op))
        zero=model(4,['0','0'],['2','3','0']);self.assertTrue(c.verify_word(zero,zero,op))
        finite=model(5,['0','0','2'],['1']);target=model(6,['0','4'],['1']);self.assertTrue(c.verify_word(finite,target,op))
        huge='9007199254740993123456789';self.assertTrue(c.verify_word(model(7,['0',huge]),model(8,[str(2*int(huge))]),op))

    def test_raw_restorer_padding_ordered_repeats_and_archive_audit(self):
        obj,a,b=bundle();audit={a['id']:a,b['id']:b}
        result=c.decode_bundle(obj,expected_models=audit)
        self.assertEqual(result,[b,b]);self.assertIsNot(result[0],result[1])
        self.assertEqual(result[0]['p'],['6','6','0']);self.assertEqual(result[0]['q'],['3','3','0'])
        self.assertEqual(result[0]['offset'],7)
        forged=copy.deepcopy(obj);forged['targets'][b['id']]['offset']=8
        with self.assertRaises(ValueError):c.decode_bundle(forged)
        new=copy.deepcopy(b);new['offset']=8;forged['targets'][b['id']]['sha256']=c.model_sha(new)
        self.assertEqual(c.decode_bundle(forged),[new,new])
        with self.assertRaises(ValueError):c.decode_bundle(forged,expected_models=audit)

    def test_literal_and_same_id_source_reference_with_explicit_common(self):
        obj,a,b=bundle('literal');self.assertEqual(c.decode_bundle(obj),[b,b])
        obj['targets'][b['id']]={'kind':'source','sha256':c.model_sha(b),'source':b['id']}
        with self.assertRaises(ValueError):c.decode_bundle(obj)
        self.assertEqual(c.decode_bundle(obj,{b['id']:b}),[b,b])
        obj['targets'][b['id']]['source']=a['id']
        with self.assertRaises(ValueError):c.decode_bundle(obj,{a['id']:a})
        obj,a,b=bundle();obj['sources']={}
        self.assertEqual(c.decode_bundle(obj,{a['id']:a}),[b,b])
        with self.assertRaises(ValueError):c.decode_bundle(obj)

    def test_meaningful_descriptor_source_digest_restorer_length_mutations(self):
        original,a,b=bundle()
        actions=[lambda x:x['bank']['SRB01:G:p2:k1'].__setitem__('gain','1'),lambda x:x['bank']['SRB01:G:p2:k1'].__setitem__('shift',2),lambda x:x['bank'].pop('SRB01:G:m2:k2'),
            lambda x:x['targets'][b['id']].__setitem__('source','A999999'),lambda x:x['targets'][b['id']].__setitem__('operator','SRB01:G:p3:k1'),lambda x:x['targets'][b['id']].__setitem__('sha256','0'*64),
            lambda x:x['targets'][b['id']].__setitem__('restorer',['4','3']),lambda x:x['targets'][b['id']].__setitem__('restorer',['3/2','3/2']),lambda x:x['targets'][b['id']].__setitem__('p_length',1),lambda x:x['targets'][b['id']].__setitem__('q_length',2),lambda x:x['targets'][b['id']].__setitem__('p_length',True),
            lambda x:x.__setitem__('mode','tail'),lambda x:x['targets'][b['id']].__setitem__('residuals',[['1']]),lambda x:x['tasks'][0].__setitem__('stratum','extra'),lambda x:x.__setitem__('index_scope','full/tail modular'),lambda x:x['sources'][a['id']].__setitem__('offset',True)]
        for action in actions:
            bad=copy.deepcopy(original);action(bad)
            with self.assertRaises(ValueError):c.decode_bundle(bad)
        source_change=copy.deepcopy(original);source_change['sources'][a['id']]['p'][0]='2'
        with self.assertRaises(ValueError):c.decode_bundle(source_change,expected_models={a['id']:a,b['id']:b})

    def test_complete_disjoint_costs_raw_support_bytes_and_common_charge(self):
        with tempfile.TemporaryDirectory() as folder:
            root=Path(folder)
            for name in set(c.SUPPORT['literal']+c.SUPPORT['bank']):
                path=root/name;path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(('raw\\n"'+name+'"').encode())
            obj,a,b=bundle(root=root);report=c.costs(obj,root=root)
            self.assertTrue(report['support_authenticated'])
            self.assertEqual(sum(report[k] for k in ('sources','bank','targets','tasks','other_envelope')),report['bundle_bytes'])
            self.assertEqual(report['support_bytes'],sum((root/r['path']).stat().st_size for r in obj['support']))
            self.assertEqual(report['complete_logical_bytes'],len(c.canonical(obj))+report['support_bytes'])
            self.assertFalse(c.costs(obj)['support_authenticated'])
            preloaded=copy.deepcopy(obj);preloaded['sources']={};common={a['id']:a};loaded=c.costs(preloaded,common,root)
            self.assertEqual(loaded['common_input_bytes'],len(c.canonical(common)))
            self.assertEqual(loaded['complete_logical_bytes'],loaded['bundle_bytes']+loaded['support_bytes']+loaded['common_input_bytes'])
            bad=copy.deepcopy(obj);bad['support'][0]['bytes']+=1
            with self.assertRaises(ValueError):c.costs(bad,root=root)
            bad=copy.deepcopy(obj);bad['support'][0]['sha256']='0'*64
            with self.assertRaises(ValueError):c.costs(bad,root=root)
            bad=copy.deepcopy(obj);bad['support'][0]['path']='../outside'
            with self.assertRaises(ValueError):c.costs(bad,root=root)
            (root/c.SUPPORT['bank'][0]).write_bytes(b'changed')
            with self.assertRaises(ValueError):c.decode_bundle(obj,root=root)

    def test_caps_and_fraction_type_syntax_controls(self):
        obj,a,b=bundle();op=obj['bank']['SRB01:G:p2:k1']
        for bad in [model(1,[]),model(1,['1e20']),model(1,['01']),model(1,['-0']),model(1,[True]),model(1,['1'],['0','1'])]:
            with self.assertRaises(ValueError):c.verify_word(bad,b,op)
        for bad in [model(1,['1']*18),model(1,['9'*65])]:
            with self.assertRaises(c.ResourceLimit):c.verify_word(bad,b,op)
        for value in ('2/4','1e5000','1/0','+1',True):
            bad=copy.deepcopy(obj);bad['targets'][b['id']]['restorer']=[value]
            with self.assertRaises(ValueError):c.decode_bundle(bad)
        with self.assertRaises(c.ResourceLimit):c.canonical_rational([1<<8193],[1])
        with self.assertRaises(c.ResourceLimit):c.canonical_rational([1]*66,[1])

if __name__=='__main__':
    unittest.main()
