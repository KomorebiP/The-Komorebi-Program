/* Exact weighted partial sums; full-index inverse differences. Komorebi P. */
import {channelConfig,channelValues,CHANNEL_DEFAULT} from './sequence-recurrence-channels-core.mjs';
export const PREFIX_SOURCE='https://github.com/KomorebiP/The-Komorebi-Program/blob/main/research/sequence-closed-forms/PREFIX_SUMS.md';
export const PREFIX_FAMILY='GF-SFA12-PREFIX-SUMS';
export const PREFIX_DEFAULT=Object.freeze({...CHANNEL_DEFAULT,kind:'prefix',t:1});
export function prefixConfig(raw){
 if(!raw||raw.kind!=='prefix'||!Object.hasOwn(raw,'t'))throw Error('Choose supported partial-sum parameters.');
 let t=raw.t;if(typeof t==='string'&&/^(0|-?[1-9]\d*)$/.test(t))t=Number(t);
 if(!Number.isSafeInteger(t)||t< -12||t>12)throw Error('Partial-sum weight t must be an integer from -12 through 12.');
 const {t:ignored,...base}=raw;return {...channelConfig({...base,kind:'recurrence'}),kind:'prefix',t};
}
export function prefixPreset(record){
 if(!record?.prefix_sum_addition||!/^SFA12-PS-(0[1-9]|1[0-2])$/.test(record.id||'')||Number(record.id.slice(-2))!==record.source_example)return null;
 return prefixConfig(record.construction_parameters);
}
export function prefixValues(raw,total){
 const c=prefixConfig(raw),{t,kind,...base}=c,calc=channelValues({...base,kind:'recurrence'},total),values=[];let previous=0n,operations=calc.operations;
 for(const a of calc.values){previous=a+BigInt(t)*previous;if(++operations>2000000||String(previous).replace('-','').length>1000)throw Error('Exact partial-sum resource limit.');values.push(previous);}
 return {values,operations};
}
export function prefixConnection(source,target,type,weight){
 try{
  if(!Number.isSafeInteger(weight))return false;
  const forward=type==='weighted-prefix';if(!forward&&type!=='prefix-difference')return false;
  const p=prefixConfig(forward?target:source),c=channelConfig(forward?source:target),{t,kind,...base}=p;
  return weight===t&&JSON.stringify(channelConfig({...base,kind:'recurrence'}))===JSON.stringify(c);
 }catch{return false;}
}
export function prefixExamples(relation){
 const a=relation.source_record,b=relation.target_record,s=a?.example_window,t=b?.example_window,w=relation.weight,forward=relation.operator_type==='weighted-prefix';
 if(!prefixConnection(a?.construction_parameters,b?.construction_parameters,relation.operator_type,w)||s?.offset!==0||t?.offset!==0||!Array.isArray(relation.examples)||relation.examples.length>8)return [];
 const valid=x=>typeof x==='string'&&/^(0|-?[1-9]\d*)$/.test(x)&&x.length<=1024;const seen=new Set();
 try{return relation.examples.map(row=>{
  const n=row.target_index;if(!Number.isSafeInteger(n)||n<0||n>12||seen.has(n)||!valid(t.terms[n]))throw Error('Invalid partial-sum row');seen.add(n);
  const expected=forward?Array.from({length:n+1},(_,k)=>({source_index:k,coefficient:String(BigInt(w)**BigInt(n-k))})):[{source_index:n,coefficient:'1'},...(n?[{source_index:n-1,coefficient:String(-w)}]:[])];
  if(JSON.stringify(expected)!==JSON.stringify(row.summands))throw Error('Invalid partial-sum operator weights');
  const terms=expected.map(e=>{if(!valid(s.terms[e.source_index]))throw Error('Missing partial-sum input');return {index:e.source_index,coefficient:e.coefficient,value:s.terms[e.source_index]};});
  const value=terms.reduce((x,e)=>x+BigInt(e.coefficient)*BigInt(e.value),0n);if(String(value)!==t.terms[n])throw Error('Partial-sum example mismatch');return {index:n,value:String(value),terms};
 });}catch{return [];}
}
