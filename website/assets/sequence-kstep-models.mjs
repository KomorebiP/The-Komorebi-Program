/* Canonical constructors for retained k-step declarations. Komorebi P. */
import {modelWindow} from './sequence-workspace-core.mjs';
export const KSTEP_MODEL_SOURCE='https://github.com/KomorebiP/The-Komorebi-Program/blob/main/research/sequence-closed-forms/RATIONAL_KSTEP_MODELS.md';
export function kstepId(id){const a=/^KFOR-LR-(\d{2})-(\d{2})-(0[12])$/.exec(id||''),b=/^KFOR-KB-(\d{2})$/.exec(id||'');return !!(a&&+a[1]>=2&&+a[1]<=16&&+a[2]>=1&&+a[2]<=4||b&&+b[1]>=7&&+b[1]<=16);}
function spec(raw){
 if(!raw||Object.keys(raw).sort().join(',')!=='kind,order,power,seed,weight'||raw.kind!=='rational-kstep'||!Number.isSafeInteger(raw.order)||raw.order<2||raw.order>16||!Number.isSafeInteger(raw.power)||raw.power<1||raw.power>4||![1,2].includes(raw.weight)||!['tail','standard'].includes(raw.seed)||raw.seed==='standard'&&(raw.power!==1||raw.weight!==1))throw Error('Choose a retained k-step declaration with complete parameters.');
 return {kind:'rational-kstep',order:raw.order,power:raw.power,weight:raw.weight,seed:raw.seed};
}
export function kstepModel(raw){
 const s=spec(raw),d=[1n,...Array(s.order).fill(-BigInt(s.weight))];let q=[1n];
 for(let r=0;r<s.power;r++){const next=Array(q.length+d.length-1).fill(0n);for(let i=0;i<q.length;i++)for(let j=0;j<d.length;j++)next[i+j]+=q[i]*d[j];q=next;}
 const p=s.seed==='standard'?[...Array(s.order-1).fill('0'),'1']:['1'],model={offset:0,p,q:q.map(String)},start=q.length-1;
 return {...model,homogeneous_start:start,seeds:modelWindow(model,0,start).terms};
}
export function validateKstepRecord(entry){
 if(!kstepId(entry?.id)||entry.offset!==0||entry.linear_addition!==true||entry.kstep_model_addition!==true||entry.model_source!==KSTEP_MODEL_SOURCE)throw Error('This is not a retained k-step model record with its constructor source.');
 const s=spec(entry.construction_parameters),standard=entry.id.startsWith('KFOR-KB-'),expected=standard?'KFOR-KB-'+String(s.order).padStart(2,'0'):'KFOR-LR-'+[s.order,s.power,s.weight].map(n=>String(n).padStart(2,'0')).join('-');
 if(entry.id!==expected||s.seed!==(standard?'standard':'tail')||entry.recurrence_order!==s.order||entry.power!==s.power||entry.weight!==s.weight||entry.kind!==(standard?'k-bonacci':'k-step reciprocal power'))throw Error('The record identifier and k-step parameters disagree.');
 const model=kstepModel(s),m=entry.construction_model;
 for(const k of ['p','q','seeds'])if(JSON.stringify(m?.[k])!==JSON.stringify(model[k]))throw Error('The retained k-step model disagrees with its complete constructor.');
 if(m.homogeneous_start!==model.homogeneous_start)throw Error('The retained recurrence start is inconsistent.');
 return model;
}
