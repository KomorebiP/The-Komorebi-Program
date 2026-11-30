"""Synthetic forced-path, independent decisions and greedy controls only."""
import copy
import hashlib
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
import check_reuse as check
import audit_benchmark as audit

def fixture():
    a={'id':'A000001','offset':-3,'p':['1','2','0'],'q':['2','0']}
    b={'id':'A000002','offset':7,'p':['6','6','0'],'q':['3','3','0']}
    task={'id':'SRB01:synthetic:1','source':a['id'],'target':b['id'],'stratum':'synthetic'}
    return a,b,task,{a['id']:a,b['id']:b}

class BenchmarkAuditTests(unittest.TestCase):
    def test_historical_manifest_prefix_survives_a_renamed_packet_root(self):
        with tempfile.TemporaryDirectory() as folder:
            root=Path(folder)/'Komorebi_Reusable_Operator_Benchmark_SRB01';file=root/'src/check_reuse.py'
            file.parent.mkdir(parents=True);file.write_bytes(b'exact source')
            old='workspaces/continuation_13_operator_reuse/src/check_reuse.py'
            self.assertEqual(audit.safe_path(root,old),file)
            self.assertEqual(audit.safe_path(root,'src/check_reuse.py'),file)
            self.assertEqual(audit.safe_path(root,'workspaces/'+root.name+'/src/check_reuse.py'),file)
            with self.assertRaises(ValueError):audit.safe_path(root,'workspaces/continuation_13_operator_reuse/../outside')

    def test_only_exact_public_receipt_hash_derivatives_are_accepted(self):
        with tempfile.TemporaryDirectory() as folder:
            root=Path(folder)/'sequence-reuse-benchmark-2026-11-30';root.mkdir()
            inner=root/'results/inner/manifest.json';outer=root/'results/outer/manifest.json';inner.parent.mkdir(parents=True);outer.parent.mkdir(parents=True)
            original=b'{"command":["machine-local-prefix/tool"]}'
            public=b'{"command":["<project>/tool"]}'
            inner.write_bytes(public)
            rawhash=hashlib.sha256(original).hexdigest();pubhash=hashlib.sha256(public).hexdigest()
            before={'path':'workspaces/continuation_13_operator_reuse/results/inner/manifest.json','sha256':rawhash,'sha256_after':rawhash}
            m={'schema_version':2,'run':{'status':'completed','exit_status':0},'checks':[{'passed':True}],'input_artifacts':[before],'outputs':[]}
            outer.write_text(json.dumps(m))
            with self.assertRaises(ValueError):audit.check_manifest(root,outer)
            mapping={'files':[{'path':'results/inner/manifest.json','local_original_sha256':rawhash,'public_sha256':pubhash}]}
            (root/'PUBLICATION_REDACTIONS.json').write_text(json.dumps(mapping))
            report=audit.check_manifest(root,outer)
            self.assertEqual(report['mapped_public_receipt_paths'],['results/inner/manifest.json'])
            self.assertFalse(report['raw_receipt_bytes_identical'])
            bad=json.loads(json.dumps(mapping));bad['files'][0]['local_original_sha256']='0'*64
            (root/'PUBLICATION_REDACTIONS.json').write_text(json.dumps(bad))
            with self.assertRaises(ValueError):audit.check_manifest(root,outer)
            (root/'PUBLICATION_REDACTIONS.json').write_text(json.dumps(mapping));inner.write_bytes(b'changed again')
            with self.assertRaises(ValueError):audit.check_manifest(root,outer)
            bad=json.loads(json.dumps(mapping));bad['files'][0]['path']='src/check_reuse.py'
            (root/'PUBLICATION_REDACTIONS.json').write_text(json.dumps(bad))
            with self.assertRaises(ValueError):audit.check_manifest(root,outer)

    def test_independent_word_record_decisions_and_mutation(self):
        a,b,task,models=fixture();bank=check.frozen_bank()
        matches=[oid for oid,op in bank.items() if check.verify_word(a,b,op)]
        records=[{'task_id':task['id'],'source':a['id'],'target':b['id'],'matches':matches,'checked_ops':8,'refused':[],'status':'matched'}]
        actual,count=audit.decision_audit({'training':[task],'heldout':[],'calibration':[]},models,bank,records)
        self.assertEqual(count,8);self.assertEqual(actual[task['id']],matches)
        bad=copy.deepcopy(records);bad[0]['matches']=[]
        with self.assertRaises(ValueError):audit.decision_audit({'training':[task],'heldout':[],'calibration':[]},models,bank,bad)

    def test_regeneration_keeps_literal_when_full_increment_is_cheaper(self):
        a,b,task,models=fixture();bank=check.frozen_bank();support=[{'path':p,'sha256':hashlib.sha256(b'').hexdigest(),'bytes':0} for p in check.SUPPORT['bank']]
        matches={task['id']:['SRB01:G:p2:k1']}
        bundle=audit.regenerate('bank',[task],models,{},bank,support,matches)
        self.assertEqual(bundle['targets'][b['id']]['kind'],'literal')
        self.assertEqual(bundle['sources'],{})
        self.assertEqual(check.decode_bundle(bundle,expected_models=models),[b])
        supplied=audit.regenerate('bank',[task],models,{b['id']:b},bank,support,matches)
        self.assertEqual(supplied['targets'][b['id']]['kind'],'source')

    def test_each_forced_request_gets_its_own_source_bound_bundle(self):
        a,b,task,models=fixture();bank=check.frozen_bank();matches={task['id']:['SRB01:G:p2:k1']}
        with tempfile.TemporaryDirectory() as folder:
            root=Path(folder)
            for p in check.SUPPORT['bank']:
                file=root/p;file.parent.mkdir(parents=True,exist_ok=True);file.write_bytes(('synthetic '+p).encode())
            support=audit.support(root,'bank')
            bundles,reports=audit.force_bundles([task,task],models,bank,support,matches,audit.independent_entry,root)
            self.assertEqual(len(bundles),2);self.assertEqual(len(reports),2)
            self.assertTrue(all(list(v['targets'].values())[0]['kind']=='advance' for v in bundles))
            self.assertTrue(all(r['raw_roundtrip']=='PASS' and r['costs']['support_authenticated'] for r in reports))
            def broken(source,target,op):
                entry=audit.independent_entry(source,target,op);entry['restorer']=['4','3'];return entry
            with self.assertRaises(ValueError):audit.force_bundles([task],models,bank,support,matches,broken,root)

if __name__=='__main__':unittest.main()
