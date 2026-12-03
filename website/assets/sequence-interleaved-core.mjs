/* Alternating declared rational sources with checked parity maps. Komorebi P. */
import {channelConfig,channelValues} from './sequence-recurrence-channels-core.mjs';
import {prefixConfig,prefixValues,PREFIX_DEFAULT} from './sequence-prefix-sums-core.mjs';
export const INTERLEAVE_SOURCE='https://github.com/KomorebiP/The-Komorebi-Program/blob/main/research/sequence-closed-forms/INTERLEAVED.md';
export const INTERLEAVE_FAMILY='GF-SFA14-INTERLEAVED';
export const INTERLEAVE_DEFAULT=Object.freeze({...PREFIX_DEFAULT,kind:'interleave'});
export function interleaveConfig(raw){
 if(raw?.kind!=='interleave')throw Error('Choose alternating-source parameters.');
 return {...prefixConfig({...raw,kind:'prefix'}),kind:'interleave'};
}
export function interleavePreset(record){
 if(!record?.interleave_addition||!/^SFA14-IL-(0[1-9]|1[0-2])$/.test(record.id||'')||Number(record.id.slice(-2))!==record.source_example)return null;
 return interleaveConfig(record.construction_parameters);
}
function inputs(raw){const c=interleaveConfig(raw),{t,kind,...base}=c;return [channelConfig({...base,kind:'recurrence'}),prefixConfig({...c,kind:'prefix'})];}
export function interleaveValues(raw,total){
 if(!Number.isSafeInteger(total)||total<1||total>128)throw Error('Use 1 through 128 alternating values.');
 const [a,b]=inputs(raw),length=Math.ceil(total/2),even=channelValues(a,length),odd=prefixValues(b,length),operations=even.operations+odd.operations;
 if(operations>2000000)throw Error('Exact alternating-source resource limit.');
 return {values:Array.from({length:total},(_,n)=>(n%2?odd:even).values[Math.floor(n/2)]),operations};
}
export function interleaveConnection(source,target,type,residue){
 try{
  if(type==='interleave'){
   if(!Array.isArray(source)||source.length!==2)return false;
   const expected=inputs(target);return JSON.stringify(channelConfig(source[0]))===JSON.stringify(expected[0])&&JSON.stringify(prefixConfig(source[1]))===JSON.stringify(expected[1]);
  }
  if(type!=='parity-section'||![0,1].includes(residue))return false;
  const expected=inputs(source)[residue],actual=residue?prefixConfig(target):channelConfig(target);
  return JSON.stringify(actual)===JSON.stringify(expected);
 }catch{return false;}
}
export function interleaveExamples(relation){
 const weave=relation.operator_type==='interleave',sources=weave?relation.input_records:[relation.source_record],target=relation.target_record;
 if(!interleaveConnection(weave?sources?.map(r=>r.construction_parameters):sources?.[0]?.construction_parameters,target?.construction_parameters,relation.operator_type,relation.residue)||!Array.isArray(relation.examples)||relation.examples.length>8||[...sources,target].some(r=>r?.example_window?.offset!==0))return [];
 const valid=x=>typeof x==='string'&&/^(0|-?[1-9]\d*)$/.test(x)&&x.length<=1024,seen=new Set();
 try{return relation.examples.map(row=>{
  const n=row.target_index,slot=weave?n%2:0,index=weave?Math.floor(n/2):2*n+relation.residue;
  if(!Number.isSafeInteger(n)||n<0||n>12||seen.has(n)||row.source_index!==index||weave&&row.input_slot!==slot)throw Error('Invalid parity index');seen.add(n);
  const value=sources[slot].example_window.terms[index];if(!valid(value)||!valid(target.example_window.terms[n])||value!==target.example_window.terms[n])throw Error('Parity example mismatch');
  return {index:n,value,terms:[{index,coefficient:'1',value,input_slot:slot}]};
 });}catch{return [];}
}
