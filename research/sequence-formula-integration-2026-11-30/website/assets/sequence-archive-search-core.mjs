/* Bounded literal-source search; lexical tags are not semantic classifications. Komorebi P. */
import {normalizeArchiveId} from './sequence-archive-text-core.mjs';
import {formulaBlocks} from './sequence-formula-blocks.mjs';
export const NOTATION_NAMES=['ordinary_gf','exponential_gf','dirichlet_gf','coefficient_extraction','recurrence','summation','product','factorial','binomial_multinomial','hypergeometric_pochhammer','modular_arithmetic','floor_ceiling','divisor_arithmetic','polynomial','radical_algebraic','exp_log','trigonometric','special_function','matrix_determinant','continued_fraction','transform_convolution','piecewise','asymptotic','differential','cross_reference','explicit_index_formula'];
export function archiveFilters(value={}){
  const field=value.field??'all',notation=value.notation??'',bucket=value.bucket??'',unit=value.unit??'lines';
  if(!['all','name','formula'].includes(field)||!(notation===''||Number.isInteger(notation)&&notation>=0&&notation<NOTATION_NAMES.length)||!(bucket===''||Number.isInteger(bucket)&&bucket>=0&&bucket<=40))throw Error('Choose a supported archive field, lexical tag and A-number range.');
  if(!['lines','blocks'].includes(unit))throw Error('Choose connected blocks or physical source lines.');
  return {field,notation,bucket,...(unit==='blocks'?{unit}: {})};
}
export const archiveUnits=(record,plan)=>plan.filters.unit==='blocks'?formulaBlocks(record.formulas):record.formulas;
export function archivePlan(manifest,query,filters={}){
  if(typeof query!=='string'||query.length>200)throw Error('Use up to 200 characters of literal text.');
  filters=archiveFilters(filters);query=query.trim();
  if(!query&&filters.notation===''&&filters.bucket==='')throw Error('Enter text, an A-number, a lexical tag, or an A-number range.');
  const label=normalizeArchiveId(query),id=label===null?null:Number(label.slice(1));
  const shards=manifest.shards.filter(s=>(id===null||s.bucket===Math.floor(id/10000))&&(filters.bucket===''||s.bucket===filters.bucket));
  return {query,id,words:label?[]:query.toLowerCase().split(/\s+/).filter(Boolean),filters,shards,bytes:shards.reduce((n,s)=>n+s.gzip_bytes,0),lines:shards.reduce((n,s)=>n+s.formula_lines,0)};
}
export function archiveMatch(record,formula,plan){
  if(plan.id!==null&&record.id!==plan.id)return false;
  if(plan.filters.notation!==''&&(formula.notation_mask&(2**plan.filters.notation))===0)return false;
  const text=(plan.filters.field==='name'?record.name:plan.filters.field==='formula'?formula.body:record.name+' '+formula.body).toLowerCase();
  return plan.words.every(w=>text.includes(w));
}
export function archiveExcerpt(body,words,limit=600){
  let hit=-1;const lower=body.toLowerCase();for(const word of words){const i=lower.indexOf(word);if(i>=0&&(hit<0||i<hit))hit=i;}
  const start=Math.max(0,hit-100),end=Math.min(body.length,start+limit);
  return (start?'…':'')+body.slice(start,end)+(end<body.length?'…':'');
}
