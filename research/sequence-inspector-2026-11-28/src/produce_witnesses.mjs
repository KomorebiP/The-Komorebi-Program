import fs from 'node:fs';
import {inspectPair,verifyCertificate} from './sequence-rational-core.mjs';
const cases=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
const results=cases.map(([a,b])=>{
 const r=inspectPair(a,b);let mutations=0;
 if(r.status==='certified'){
   const c=structuredClone(r.certificate);c.denominator[0]='0';if(verifyCertificate(c))throw Error('Zero-denominator mutation accepted');mutations++;
   if(a.valuation!==null){const d=structuredClone(r.certificate);d.numerator[0]=String(BigInt(d.numerator[0])+1n);if(verifyCertificate(d))throw Error('False numerator mutation accepted');mutations++;}
 }
 return {...r,rejected_mutations:mutations};
});
fs.writeFileSync(process.argv[3],JSON.stringify(results)+'\n');
