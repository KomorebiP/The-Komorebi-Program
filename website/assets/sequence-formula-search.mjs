/* One search, separately typed evidence and connected declarations. Komorebi P. */
import {searchFormulas,formulaSearchQuery,matchesFormulaText} from './sequence-formula-library.mjs';
import {polynomial} from './sequence-rational-core.mjs';
export const FORMULA_EVIDENCE=Object.freeze(['all','maintained','checked','certified']);
export function evidenceFilter(value='all'){
 if(!FORMULA_EVIDENCE.includes(value))throw Error('Choose a supported formula evidence filter.');return value;
}
export function checkedFormulaLibrary(data){
 if(data?.schema!==1||!Array.isArray(data.records))throw Error('Invalid checked formula index.');
 const groups=new Map(),seen=new Set();
 for(const r of data.records){
  if(!/^A\d{6}$/.test(r.oeis_id||'')||!/^SFA-08:source:A\d{6}:\d+:[a-f0-9]{16}$/.test(r.record_id||'')||seen.has(r.record_id)||r.verification!=='finite_checked'||r.source_identity!=='CONDITIONAL'||typeof r.parsed?.math_source!=='string'||!Array.isArray(r.parsed.aliases))throw Error('Invalid checked declaration.');
  if(!r.record_id.startsWith('SFA-08:source:'+r.oeis_id+':'))throw Error('Source owner mismatch.');
  seen.add(r.record_id);
  if(r.model&&(!r.model_certificate||r.model_certificate.status!=='EXACT_FOR_PARSED_EXPRESSION'||r.model.first_index!==r.parsed.domain.first_index))throw Error('Invalid expression certificate metadata.');
  if(!groups.has(r.oeis_id))groups.set(r.oeis_id,{collection:'archive',id:r.oeis_id,record_id:'SUI-01:archive:'+r.oeis_id,title:data.source_names?.[r.oeis_id]||r.oeis_id,oeis:[r.oeis_id],evidence:'checked-source',url:'sequence-library.html?source-formula='+r.oeis_id+'#sequence-formulas',source_leads:[]});
  groups.get(r.oeis_id).source_leads.push(r);
 }
 return [...groups.values()].sort((a,b)=>a.id.localeCompare(b.id));
}
function sourceText(group,row){
 const model=row.model;
 return [group.id,group.title,row.record_id,row.parsed.math_source,...row.parsed.aliases.map(a=>a.name+' = '+a.source),'n >= '+row.parsed.domain.first_index,model?'ordinary generating function B(x)=P(x)/Q(x); P(x)='+polynomial(model.p,model.p.length)+'; Q(x)='+polynomial(model.q,model.q.length)+'; recurrence sum(j=0..'+model.order+') q[j] b(m-j)=0':''].join(' ');
}
export function searchCheckedFormulas(groups,query,filter='checked'){
 evidenceFilter(filter);const plan=formulaSearchQuery(query);if(filter==='maintained')return [];
 return groups.flatMap(group=>{
  if(plan.label&&plan.label!==group.id)return [];
  const source_leads=group.source_leads.filter(r=>(filter!=='certified'||!!r.model)&&(!plan.label?matchesFormulaText(sourceText(group,r),plan):true));
  return source_leads.length?[{...group,source_leads}]:[];
 });
}
export function searchUnifiedFormulas(maintained,checked,query,filter='all'){
 evidenceFilter(filter);formulaSearchQuery(query);
 const library=filter==='all'||filter==='maintained'?searchFormulas(maintained,query):[];
 const sources=filter==='maintained'?[]:searchCheckedFormulas(checked,query,filter);
 const records=[];for(let i=0;i<Math.max(library.length,sources.length);i++){if(library[i])records.push(library[i]);if(sources[i])records.push(sources[i]);}
 return {records,counts:{maintained_records:library.length,source_sequences:sources.length,source_declarations:sources.reduce((n,r)=>n+r.source_leads.length,0),certified_declarations:sources.reduce((n,r)=>n+r.source_leads.filter(f=>f.model).length,0)}};
}
