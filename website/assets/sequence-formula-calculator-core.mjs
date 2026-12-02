/* Exact windows of retained formula certificates; no source admission. Komorebi P. */
import {modelWindow,WINDOW_LIMITS} from './sequence-workspace-core.mjs';
export const FORMULA_LIMITS=Object.freeze({order:64,inputDigits:128,astNodes:4096,astDepth:64,astBytes:32768,localStart:WINDOW_LIMITS.start,count:WINDOW_LIMITS.count,timeout:12000});
const integer=/^(?:0|-?[1-9]\d*)$/,hex=/^[a-f0-9]{64}$/;
const fail=()=>{throw Error('This declaration has no valid retained expression certificate.');};
function index(value){if(typeof value!=='string'||!integer.test(value)||value.length>6)fail();const n=Number(value);if(!Number.isSafeInteger(n)||Math.abs(n)>4096)fail();return n;}
function coefficients(values,max){if(!Array.isArray(values)||!values.length||values.length>max)fail();for(const x of values)if(typeof x!=='string'||!integer.test(x)||x.replace('-','').length>FORMULA_LIMITS.inputDigits)fail();return values;}
function astJSON(ast){
 let nodes=0;
 function visit(v,depth){if(++nodes>FORMULA_LIMITS.astNodes||depth>FORMULA_LIMITS.astDepth)fail();if(Array.isArray(v)){if(!v.length||v.length>4)fail();for(const child of v)visit(child,depth+1);}else if(typeof v==='number'){if(!Number.isSafeInteger(v))fail();}else if(typeof v!=='string'||v.length>128||!/^[\x20-\x7e]+$/.test(v))fail();}
 visit(ast,0);const text=JSON.stringify(ast);if(text.length>FORMULA_LIMITS.astBytes)fail();return text;
}
async function sha(text){const raw=await crypto.subtle.digest('SHA-256',new TextEncoder().encode(text));return Array.from(new Uint8Array(raw),x=>x.toString(16).padStart(2,'0')).join('');}
export function formulaCalculatorState(value){
 if(value==null)return null;
 if(typeof value!=='object'||Array.isArray(value)||Object.keys(value).some(k=>!['declaration_id','model_binding_sha256','start','count'].includes(k))||!/^SFA-08:source:A\d{6}:\d+:[a-f0-9]{16}$/.test(value.declaration_id||'')||!hex.test(value.model_binding_sha256||'')||!Number.isSafeInteger(value.start)||Math.abs(value.start)>8192||!Number.isSafeInteger(value.count)||value.count<1||value.count>FORMULA_LIMITS.count)throw Error('Invalid saved formula calculator.');
 return {declaration_id:value.declaration_id,model_binding_sha256:value.model_binding_sha256,start:value.start,count:value.count};
}
export async function validateFormulaCertificate(input){
 // Trust originates in the pinned SFA-08 catalogue and its offline symbolic
 // checker. These checks bind a retained expression/model, not an arbitrary
 // user-authored certificate or the truth of an external OEIS identification.
 const row=structuredClone(input),m=row?.model,c=row?.model_certificate,d=row?.parsed?.domain;
 if(!/^A\d{6}$/.test(row?.oeis_id||'')||!new RegExp('^SFA-08:source:'+row.oeis_id+':\\d+:[a-f0-9]{16}$').test(row.record_id||'')||row.source_identity!=='CONDITIONAL'||!hex.test(row.source_record_sha256||'')||!hex.test(row.source_block_sha256||'')||!m||!c||!d||c.status!=='EXACT_FOR_PARSED_EXPRESSION'||c.source_identity!=='CONDITIONAL'||!hex.test(c.model_binding_sha256||'')||c.record_id!=='SFA-08:model-certificate:'+c.model_binding_sha256)fail();
 const first=index(m.first_index),offset=index(d.archived_offset);
 if(m.first_index!==d.first_index||first<offset||d.tail_only!==(first>offset)||m.method!=='SFA-08:structural-quasi-exponential'||!Number.isInteger(m.order)||m.order<1||m.order>FORMULA_LIMITS.order||!Number.isInteger(m.period)||m.period<1||m.period>32||c.phase_count!==m.period||c.annihilator_order!==m.order||c.initial_values_checked!==m.order||!hex.test(m.expanded_ast_sha256||''))fail();
 coefficients(m.p,m.order);coefficients(m.q,m.order+1);
 if(m.q.length!==m.order+1||m.q[0]==='0'||m.q.at(-1)==='0'||!Array.isArray(m.seeds)||m.seeds.length!==m.order)fail();
 if(await sha(astJSON(row.parsed.expanded_ast))!==m.expanded_ast_sha256)fail();
 const binding=await sha(JSON.stringify({ast:m.expanded_ast_sha256,first_index:m.first_index,p:m.p,period:m.period,q:m.q}));
 if(binding!==c.model_binding_sha256)fail();
 const model={p:m.p,q:m.q,offset:first};
 const seeds=modelWindow(model,0,m.order);if(seeds.terms.some((x,i)=>x!==m.seeds[i]))fail();
 const w=row.window;
 if(!w||w.offset!==m.first_index||!Array.isArray(w.terms)||w.terms.length!==row.checked_terms||w.terms.length<20||w.terms.length>24||!Number.isInteger(row.holdout_terms)||row.holdout_terms<8||row.holdout_terms>=row.checked_terms)fail();
 const checked=modelWindow(model,0,w.terms.length);if(checked.terms.some((x,i)=>x!==w.terms[i]))fail();
 return {row,model,first,offset};
}
export async function formulaWindow(input,start,count=24){
 const {row,model,first,offset}=await validateFormulaCertificate(input);
 if(!Number.isSafeInteger(start)||start<first||start-first>FORMULA_LIMITS.localStart||!Number.isSafeInteger(count)||count<1||count>FORMULA_LIMITS.count)throw Error('Use a starting index from '+first+' through '+(first+FORMULA_LIMITS.localStart)+' and 1–'+FORMULA_LIMITS.count+' values.');
 const values=modelWindow(model,start-first,count),m=row.model,c=row.model_certificate;
 return {engine:'SFA-10:certificate-window',record_id:'SFA-10:window:'+row.record_id,declaration_id:row.record_id,owner_id:row.oeis_id,certificate_id:c.record_id,model_binding_sha256:c.model_binding_sha256,source_record_sha256:row.source_record_sha256,source_block_sha256:row.source_block_sha256,source_url:row.source_url,attribution:row.parsed.attribution||'',license:'OEIS Foundation Inc. and contributors, CC BY-SA 4.0; derived implementation Komorebi P.',formula:{expression:row.parsed.expression_source,aliases:row.parsed.aliases.map(a=>({name:a.name,expression:a.source})),domain:structuredClone(row.parsed.domain)},model:{first_index:m.first_index,period:m.period,order:m.order,p:[...m.p],q:[...m.q]},first_index:first,archived_offset:offset,local_start:start-first,start,count,offset:start,terms:values.terms,integer:values.integer,operations:values.operations,source_identity:'CONDITIONAL',scope:'Exact values of this retained parsed expression for n ≥ '+first+'. Full OEIS sequence identity remains conditional.'};
}
export function formulaCSV(report){
 if(report?.engine!=='SFA-10:certificate-window'||report.source_identity!=='CONDITIONAL')throw Error('Calculate a formula window first.');
 const quote=x=>'"'+String(x).replaceAll('"','""')+'"';
 const header=['declaration_id','certificate_id','model_binding_sha256','source_record_sha256','index','exact_value','source_identity'];
 return header.join(',')+'\r\n'+report.terms.map((value,i)=>[report.declaration_id,report.certificate_id,report.model_binding_sha256,report.source_record_sha256,report.start+i,value,report.source_identity].map(quote).join(',')).join('\r\n')+'\r\n';
}
