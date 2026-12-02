/* Source leads retain scalar definitions, domains and distinct evidence. Komorebi P. */
import {mathLine} from './sequence-math.mjs';
import {polynomial} from './sequence-rational-core.mjs';
const node=(tag,text,parent)=>{const el=document.createElement(tag);if(text!==undefined)el.textContent=text;parent?.append(el);return el;};
export function expressionTex(t){
 const op=t[0],a=t[1],b=t[2],wrap=x=>'\\left('+expressionTex(x)+'\\right)';
 if(op==='const')return t[2]===1?String(a):'\\frac{'+a+'}{'+t[2]+'}';
 if(op==='n')return 'n';
 if(op==='symbol')return '\\mathrm{'+a.replaceAll('_','\\_')+'}';
 if(op==='neg')return '-'+wrap(a);
 if(op==='add'||op==='sub')return wrap(a)+(op==='add'?'+':'-')+wrap(b);
 if(op==='mul')return wrap(a)+'\\,'+wrap(b);
 if(op==='div')return '\\frac{'+expressionTex(a)+'}{'+expressionTex(b)+'}';
 if(op==='pow')return wrap(a)+'^{'+expressionTex(b)+'}';
 if(op==='mod')return wrap(a)+'\\bmod '+wrap(b);
 if(op==='call'){
  const x=expressionTex(t[2]);
  if(a==='floor'||a==='ceil')return '\\left\\l'+(a==='floor'?'floor':'ceil')+' '+x+'\\right\\r'+(a==='floor'?'floor':'ceil');
  if(a==='sqrt')return '\\sqrt{'+x+'}';
  if(a==='binomial')return '\\binom{'+x+'}{'+expressionTex(t[3])+'}';
  if(a==='factorial')return wrap(t[2])+'!';
  if(a==='fib')return 'F_{'+x+'}';
 }
 throw Error('Unsupported contextual expression.');
}
export function contextualRows(data,ids){
 if(data.schema!==1||!Array.isArray(data.records))throw Error('Invalid checked formula index.');
 return data.records.filter(r=>ids.includes(r.oeis_id));
}
export function sourceWindow(row){
 const first=row?.window?.offset,terms=row?.window?.terms;
 if(!/^-?(0|[1-9]\d*)$/.test(first||'')||!Array.isArray(terms)||!terms.length||terms.some(x=>!/^(-?[1-9]\d*|0)$/.test(x)))throw Error('Invalid source value window.');
 const exact=BigInt(first);if(exact < -4096n||exact>4096n)throw Error('Source index is outside the supported reader range.');
 return {offset:Number(exact),terms:[...terms],status:'Stored source window; finite agreement only. External sequence identity CONDITIONAL.'};
}
export function appendContextualFormulas(host,rows,{open=false,embedded=false}={}){
 if(!rows.length)return null;
 const group=node(embedded?'section':'details',undefined,host);group.dataset.contextualGroup='true';group.className='uws-contextual-group';if(!embedded)group.open=open;
 if(!embedded)node('summary',rows.length+' checked source '+(rows.length===1?'lead':'leads')+' · definitions and starting indices retained',group);
 node('p','These expressions agree with the retained finite source values. Their identification with an entire OEIS sequence remains conditional.',group);
 for(const r of rows){
  const article=node('article',undefined,group);article.dataset.contextualFormula=r.record_id;article.className='uws-formula';
  node('h4',r.oeis_id+' · '+(r.parsed.aliases.length?'Formula with local definitions':'Formula with an index condition'),article);
  const domain=r.parsed.domain;
  node('p','Valid starting index: n ≥ '+domain.first_index+'. Archived sequence offset: '+domain.archived_offset+(domain.tail_only?' · tail only.':'.'),article).className='uws-contextual-domain';
  const tex='a(n)='+expressionTex(r.parsed.expression_ast);article.append(mathLine('a(n) = '+r.parsed.expression_source,tex.length<5000?tex:'','uws-contextual-expression'));
  for(const alias of r.parsed.aliases)article.append(mathLine(alias.name+' = '+alias.source,'\\mathrm{'+alias.name.replaceAll('_','\\_')+'}='+expressionTex(alias.ast),'uws-contextual-alias'));
  node('p',r.checked_terms+' exact source values checked from n='+r.window.offset+'; '+r.holdout_terms+' retained as holdout checks.',article);
  if(r.model){
   const details=node('details',undefined,article);details.dataset.contextualModel='true';node('summary','Derived generating function and recurrence',details);
   node('p','Exact for the parsed expression f: set b(m)=f('+r.model.first_index+'+m), m ≥ 0. This certificate does not establish the external OEIS identity.',details);
   details.append(mathLine('B(x) = Σ(m≥0) b(m)x^m = P(x)/Q(x)','B(x)=\\sum_{m\\ge0}b(m)x^m=\\frac{P(x)}{Q(x)}'));
   for(const [name,coeff] of [['P',r.model.p],['Q',r.model.q]])node('p',name+'(x) = '+polynomial(coeff,coeff.length),details).className='uws-contextual-polynomial';
   node('p','Recurrence: Σ(j=0..'+r.model.order+') q[j] b(m−j)=0 for m ≥ '+r.model.order+'. Coefficients q[j] are those of Q(x), in ascending order.',details);
   const seed=node('details',undefined,details);node('summary','Initial values and certificate',seed);node('pre','b(0..'+(r.model.order-1)+') = '+r.model.seeds.join(', '),seed);node('p','Denominator coefficients: '+r.model.q.join(', '),seed);node('p',r.model_certificate.record_id+' · '+r.model_certificate.phase_count+' exact residue classes.',seed);
  }
  const source=node('details',undefined,article);node('summary','Connected source lines, attribution and evidence',source);
  node('pre',r.source_lines.map(x=>x.body).join('\n'),source);
  node('p','Source lines '+r.source_lines.map(x=>x.line).join(', ')+' · source record SHA-256 '+r.source_record_sha256,source);
  node('p',r.parsed.attribution||'Attribution is retained in the source record; no terminal author citation was present in this block.',source);
  node('p','OEIS Foundation Inc. and contributors · CC BY-SA 4.0. Parsing and derived expression certificates: Komorebi P.',source);
  const a=node('a','OEIS source '+r.oeis_id,source);a.href=r.source_url;
 }
 return group;
}
