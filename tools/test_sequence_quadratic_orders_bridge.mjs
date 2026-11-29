import fs from 'node:fs';
import {classify} from '../website/assets/sequence-quadratic-orders-core.mjs';
const input=JSON.parse(fs.readFileSync(0,'utf8'));
const rows=input.map(values=>classify(...values));
for(const values of [['1/0','1','1'],['bad','1','1'],['1'.repeat(33),'1','1']]){
 let rejected=false;try{classify(...values);}catch{rejected=true;}if(!rejected)throw Error('Invalid coefficient was accepted');
}
process.stdout.write(JSON.stringify(rows));
