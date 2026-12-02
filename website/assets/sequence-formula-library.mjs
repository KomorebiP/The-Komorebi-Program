/* Maintained records and explicit associations, never inferred identities. Komorebi P. */
import {storedFormulas} from './sequence-formula-blocks.mjs';
const aid=value=>typeof value==='string'&&/^A\d{6}$/.test(value);
export function associatedLabels(record){
  const declared=Array.isArray(record.oeis)?[...record.oeis]:[record.oeis];
  if(['rational','coverage','archive'].includes(record.collection)&&aid(record.id))declared.push(record.id);
  return [...new Set(declared.filter(aid))];
}
export function formulaLibrary(entries,records){
  const interactive=new Map(entries.map(e=>[e.id,e]));
  return records.flatMap(r=>{
    const entry=r.collection==='interactive'?interactive.get(r.id):r.reading;
    if(!entry)return [];
    const formulas=storedFormulas(entry);if(!formulas.length)return [];
    return [{...r,...(entry.construction_parameters?{construction_parameters:structuredClone(entry.construction_parameters)}:{}),...(entry.recurrence_channel_addition?{channel_parameters:structuredClone(entry.construction_parameters)}:{}),formulas,example_window:{offset:entry.offset,terms:Array.isArray(entry.terms)?entry.terms.slice(0,24):[]},library_relations:Array.isArray(entry.library_relations)?entry.library_relations.map(edge=>({...edge})):[],oeis:associatedLabels({...r,oeis:r.oeis??entry.oeis}),status:entry.status||'See the maintained record for assumptions and evidence.'}];
  });
}
export function relatedFormulas(library,labels,exclude){
  const wanted=new Set(labels);return library.filter(r=>r.record_id!==exclude&&r.oeis.some(id=>wanted.has(id)));
}
const normalizeFormulaText=value=>String(value).toLowerCase().replaceAll('−','-').replaceAll('×','*').replaceAll('≥','>=').replaceAll('≤','<=').replaceAll('⌊','floor(').replaceAll('⌋',')').replaceAll('⌈','ceil(').replaceAll('⌉',')').replace(/\bceiling(?=\s*\()/g,'ceil').replace(/\bbinom(?=\s*\()/g,'binomial').replace(/\bfib(?=\s*\()/g,'fibonacci');
export function formulaSearchQuery(query){
  if(typeof query!=='string'||query.length>200)throw Error('Use up to 200 characters.');
  const value=query.trim(),label=/^[Aa]?\d{1,6}$/.test(value)?'A'+String(Number(value.replace(/^a/i,''))).padStart(6,'0'):null;
  const expression=/^(?:[A-Za-z][A-Za-z0-9_]*\s*(?:\(|[=^*/+\-])|[⌊⌈(]|\d.*[=^*/()+\-])/.test(value)?normalizeFormulaText(value).replace(/\s+/g,''):null;
  return {label,expression,words:normalizeFormulaText(value).split(/\s+/).filter(Boolean)};
}
export function matchesFormulaText(text,plan){
  const normal=normalizeFormulaText(text),compact=normal.replace(/\s+/g,'');return plan.expression?compact.includes(plan.expression):plan.words.every(w=>normal.includes(w)||compact.includes(w.replace(/\s+/g,'')));
}
export function searchFormulas(library,query){
  const plan=formulaSearchQuery(query),{label}=plan;
  return library.filter(r=>label?r.oeis.includes(label):matchesFormulaText([r.id,r.title,...r.formulas.flatMap(f=>[f.title,f.expression,f.note,f.kind])].join(' '),plan));
}
