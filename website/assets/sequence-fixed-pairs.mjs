/* Bound fixed-model causal checks; separate from archived endpoint censuses. Komorebi P. */
import {inspectPair,verifyCertificate,LIMITS} from './sequence-rational-core.mjs';
import {kstepId,validateKstepRecord} from './sequence-kstep-models.mjs';
import {sectionId,validateSectionRecord} from './sequence-section-models.mjs';
const integer=/^-?(0|[1-9]\d*)$/,hash=/^[a-f0-9]{64}$/;
const canonical=value=>Array.isArray(value)?value.map(canonical):value&&typeof value==='object'?Object.fromEntries(Object.keys(value).sort().map(k=>[k,canonical(value[k])])):value;
const same=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
const SCOPE='Fixed aligned-local declared P/Q models. Origins are retained metadata; no absolute-index shift, external OEIS identity or universal recurrence transfer is asserted.';
export const authoredId=id=>/^SFA(?:11-RC|12-PS|14-IL)-\d{2}$/.test(id||'')||kstepId(id)||sectionId(id);
export function fixedEndpoint(value){
 if(!value||!authoredId(value.id)||value.collection!=='interactive'||value.record_id!=='SINS-01:interactive:'+value.id||!hash.test(value.record_sha256||'')||!hash.test(value.model_sha256||''))throw Error('Choose a retained authored construction with its record and model receipts.');
 return {collection:'interactive',id:value.id,record_id:value.record_id,record_sha256:value.record_sha256,model_sha256:value.model_sha256};
}
function checked(model){
 if(!model||typeof model.id!=='string'||!Number.isSafeInteger(model.offset))throw Error('Missing fixed model identifier or index origin.');
 for(const p of [model.p,model.q])if(!Array.isArray(p)||!p.length||p.length>LIMITS.degree+1||p.some(x=>typeof x!=='string'||!integer.test(x)||x.replace(/^-/,'').length>LIMITS.inputDigits))throw Error('Invalid fixed model or documented coefficient limit.');
 if(BigInt(model.q[0])===0n)throw Error('The denominator must be regular at zero.');
 const v=model.p.findIndex(x=>BigInt(x)!==0n);
 return {...model,binding:model.binding?structuredClone(model.binding):undefined,valuation:v<0?null:v,p:model.p.slice(),q:model.q.slice()};
}
async function digest(value){const raw=await crypto.subtle.digest('SHA-256',new TextEncoder().encode(JSON.stringify(value)));return Array.from(new Uint8Array(raw),x=>x.toString(16).padStart(2,'0')).join('');}
export async function bindAuthoredModel(entry){
 if(kstepId(entry?.id))validateKstepRecord(entry);
 if(sectionId(entry?.id))validateSectionRecord(entry);
 if(!authoredId(entry?.id)||!entry.construction_model||!hash.test(entry.record_sha256||''))throw Error('This record has no supported retained construction model.');
 const m=checked({id:entry.id,offset:entry.offset,p:entry.construction_model.p,q:entry.construction_model.q});
 const model_sha256=await digest([m.id,m.offset,m.p,m.q]);
 const endpoint=fixedEndpoint({collection:'interactive',id:m.id,record_id:'SINS-01:interactive:'+m.id,record_sha256:entry.record_sha256,model_sha256});
 return {...m,binding:{kind:'authored',...endpoint,source_identity:'DECLARED',proof_sources:[...new Set([...entry.formulas.map(f=>f.source),entry.model_source].filter(Boolean))]}};
}
export function bindArchivedModel(model,models_sha256){
 const m=checked(model);if(!/^A\d{6}$/.test(m.id)||!hash.test(models_sha256||''))throw Error('Choose a hash-bound archived model.');
 return {...m,binding:{kind:'archived',record_id:'SINS-01:rational:'+m.id,models_sha256,source_identity:'CONDITIONAL'}};
}
function bare(m){return {id:m.id,offset:m.offset,p:m.p,q:m.q};}
const certificateId=(a,b)=>['SFA-13:fixed-pair',a.id,a.binding.model_sha256||a.binding.models_sha256,b.id,b.binding.model_sha256||b.binding.models_sha256].join(':');
export async function verifyFixedPair(c,expected){
 try{
  if(c.schema!=='SFA13:fixed-pair-v1'||c.grammar!=='causal'||c.domain!=='Q[[x]]'||c.census_membership!==false||c.scope!==SCOPE||!expected)return false;
  const a=checked(c.source),b=checked(c.target),s=checked(expected.source),t=checked(expected.target);
  if(c.record_id!==certificateId(s,t))return false;
  if(![a,b].some(m=>m.binding?.kind==='authored'))return false;
  if(!same(c.source,s)||!same(c.target,t))return false;
  for(const m of [a,b]){
   if(m.binding?.kind==='authored'){
    fixedEndpoint(m.binding);if(m.binding.id!==m.id||m.binding.model_sha256!==await digest([m.id,m.offset,m.p,m.q])||m.binding.source_identity!=='DECLARED')return false;
   }else if(m.binding?.kind!=='archived'||m.binding.record_id!=='SINS-01:rational:'+m.id||!hash.test(m.binding.models_sha256||'')||m.binding.source_identity!=='CONDITIONAL')return false;
  }
  const allowed=b.valuation===null||(a.valuation!==null&&b.valuation>=a.valuation);if(c.allowed!==allowed)return false;
  if(!allowed)return c.witness===null&&same(c.obstruction,{source_valuation:a.valuation,target_valuation:b.valuation});
  if(!same(Object.keys(c.witness).sort(),['schema','domain','source','target','numerator','denominator','identity'].sort())||c.witness.identity!=='N*P_source*Q_target = D*P_target*Q_source')return false;
  return same(c.witness.source,bare(a))&&same(c.witness.target,bare(b))&&verifyCertificate(c.witness);
 }catch{return false;}
}
export async function inspectFixedPair(source,target){
 try{
  const a=checked(source),b=checked(target),result=inspectPair(a,b);
  if(result.status==='unavailable')return {status:'unavailable',reason:result.reason};
  const old=result.certificate,witness=old?{schema:old.schema,domain:old.domain,source:structuredClone(old.source),target:structuredClone(old.target),numerator:old.numerator.slice(),denominator:old.denominator.slice(),identity:old.identity}:null;
  const certificate={schema:'SFA13:fixed-pair-v1',record_id:certificateId(a,b),grammar:'causal',domain:'Q[[x]]',source:a,target:b,allowed:result.allowed,census_membership:false,witness,obstruction:result.allowed?null:{source_valuation:a.valuation,target_valuation:b.valuation},scope:SCOPE};
  if(!await verifyFixedPair(certificate,{source:a,target:b}))throw Error('Independent bound certificate check failed.');
  return {status:result.allowed?'certified':'excluded',allowed:result.allowed,certificate};
 }catch(error){return {status:'unavailable',reason:error.message};}
}
