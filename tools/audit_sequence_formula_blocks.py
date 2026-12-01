"""Independent Python/JS source partition replay. Komorebi P."""
import argparse,gzip,hashlib,json,subprocess
from pathlib import Path
from sequence_formula_blocks import formula_blocks,block_parts,PARSER_PROFILE
def main():
 p=argparse.ArgumentParser();p.add_argument('--output',type=Path,required=True);p.add_argument('--node',default='node');a=p.parse_args()
 root=Path(__file__).resolve().parents[1];folder=root/'research/sequence-access-2026-11-30/data/archive';shards=[];lines=labels=blocks=0
 for bucket in range(41):
  source=json.loads(gzip.decompress((folder/f'{bucket:02d}.json.gz').read_bytes()));digest=hashlib.sha256();count=0
  for record in source['records']:
   grouped=formula_blocks(record['formulas']);assert [line for b in grouped for line in b['lines']]==record['formulas']
   for b in grouped:assert [l for p in block_parts(b) for l in p['lines']]==b['lines']
   digest.update((json.dumps([record['id'],[[b['first'],b['last'],b['closed'],b['reason'],b['diagnostics'],[[p['first'],p['last'],p['role']] for p in block_parts(b)]] for b in grouped]],ensure_ascii=False,separators=(',',':'))+'\n').encode())
   count+=len(grouped);lines+=len(record['formulas']);labels+=1
  shards.append(dict(bucket=bucket,blocks=count,boundaries_sha256=digest.hexdigest()));blocks+=count
 js=json.loads(subprocess.check_output([a.node,str(root/'tools/audit_sequence_formula_blocks.mjs'),str(folder)],text=True,encoding='utf-8'))
 assert js['shards']==shards and (lines,labels,blocks)==(js['lines'],js['labels'],js['blocks'])
 assert (lines,labels)==(547653,193545)
 result=dict(record_id='SFA-04:source-partition-replay',parser_profile=PARSER_PROFILE,status='PASS',evidence='COMPUTATIONAL',lines=lines,labels=labels,blocks=blocks,expression_segments=js['expression_segments'],roles=js['roles'],diagnostics=js['diagnostics'],shards=shards,scope='Two local implementations agree on retained source partitions, roles and diagnostics; every source line and every segmented line is conserved. No semantic parser completeness or formula truth follows.')
 a.output.parent.mkdir(parents=True,exist_ok=True);a.output.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8');print(json.dumps({k:v for k,v in result.items() if k!='shards'}))
if __name__=='__main__':main()
