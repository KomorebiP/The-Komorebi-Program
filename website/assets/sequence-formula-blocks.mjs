/* Lossless reading structure only. Komorebi P. */
export const PARSER_PROFILE='SFA-04:connected-context-v2';
const attribution=/^\s*-\s+_[^_]+_,/,condition=/^\s*(?:For|where|with|if|when|provided|assuming|unless)\b/i;
export function scanSource(text){
 let masked='',quote=null,escaped=false;
 for(let i=0;i<text.length;i++){
  const c=text[i];
  if(quote){masked+=' ';if(escaped)escaped=false;else if(c==='\\')escaped=true;else if(c===quote)quote=null;}
  else if(c==='"'||c==="'"&&(i===0||!(/[\p{L}\p{N}]/u.test(text[i-1])||'_.)]}'.includes(text[i-1])))){quote=c;masked+=' ';}
  else masked+=c;
 }
 const markers=[...masked.matchAll(/\((Start|End)\)/gi)].map(m=>m[1].toLowerCase());
 return {masked,markers,brackets:[...masked.replace(/\((?:Start|End)\)/gi,'').matchAll(/[()\[\]{}]/g)].map(m=>m[0]),quote_open:quote!==null};
}
export function lineRole(text){
 const s=scanSource(text);if(s.markers.length)return 'context';
 if(attribution.test(text)||/^\s*From\s+_/i.test(text))return 'attribution';
 if(condition.test(text))return 'condition';
 if(/^\s*(?:Here\b|Note\b|Proof\b|Example\b|\||-{4})/i.test(text))return 'context';
 return /=|\bg\.?f\.?\b|\bSum\b|\bProduct\b/i.test(s.masked)?'expression':'context';
}
function advance(stack,brackets,diagnostics){
 const pairs={')':'(',']':'[','}':'{'};
 for(const c of brackets){if('([{'.includes(c))stack.push(c);else if(!stack.length||stack.pop()!==pairs[c])diagnostics.add('mismatched_delimiter');}
}
function conditionHeader(text){return condition.test(text)&&(text.trimEnd().endsWith(':')||!(/\s+-\s+_[^_]+_,/.test(text)||/\bthen\b\s+\S/i.test(scanSource(text).masked)));}
export function formulaBlocks(formulas){
 if(!Array.isArray(formulas))throw Error('Missing archived formula lines.');
 const blocks=[];let current=null,explicit=0;
 for(const [index,f] of formulas.entries()){
  if(typeof f.body!=='string'||!Number.isSafeInteger(f.line)||f.line<0)throw Error('Invalid source line.');
  if(index&&f.line<=formulas[index-1].line)throw Error('Source lines must be in strictly increasing physical order');
  const scan=scanSource(f.body),starts=scan.markers.includes('start'),previous=current?.lines.at(-1),adjacent=previous&&f.line===previous.line+1;
  const tailCondition=condition.test(f.body)&&!f.body.trimEnd().endsWith(':'),operator=/^\s*[+*/^\-]/.test(f.body)&&!attribution.test(f.body);
  const continued=adjacent&&!current.stop&&(explicit>0||!starts&&(current.stack.length||/[=+*/^,\\]\s*$/.test(previous.body)||/^\s{2,}\S/.test(f.body)||/^\s*From\s+_[^_]+_.*:\s*$/i.test(previous.body)||conditionHeader(previous.body)&&(!current.math||previous.body.trimEnd().endsWith(':'))||/^\s*-\s+_[^_]+_,\s+[A-Z][a-z]{2}\s+\d{1,2}\s+\d{4}/.test(f.body)||operator&&current.math&&!/[.;]\s*$/.test(previous.body)||tailCondition&&current.math||/^\s*a\(\s*-?\d+\s*\)\s*=/.test(f.body)&&current.recurrence));
  if(!continued){current={id:'SRD-01:block:'+f.line,lines:[],reason:starts?'explicit OEIS block':'source entry',closed:true,stack:[],diagnostics:new Set(),stop:false,math:false,recurrence:false,profile:PARSER_PROFILE};blocks.push(current);}
  for(const marker of scan.markers){if(marker==='start'){explicit++;current.reason='explicit OEIS block';current.closed=false;}else if(explicit){explicit--;current.closed=explicit===0;}else current.diagnostics.add('orphan_end');}
  current.lines.push({...f});advance(current.stack,scan.brackets,current.diagnostics);if(scan.quote_open)current.diagnostics.add('unclosed_quote');
  current.math||=lineRole(f.body)==='expression';current.recurrence||=/a\(\s*n\s*[-+]\s*\d+/.test(scan.masked);
  current.stop=scan.markers.at(-1)==='end'&&explicit===0;
  if(explicit&&formulas[index+1]?.line!==f.line+1){current.closed=false;explicit=0;}
 }
 return blocks.map(({stack,stop,math,recurrence,diagnostics,...b})=>{
  if(stack.length)diagnostics.add('unclosed_delimiter');if(!b.closed)diagnostics.add('unclosed_start');
  return {...b,diagnostics:[...diagnostics].sort(),body:b.lines.map(f=>f.body).join('\n'),first:b.lines[0].line,last:b.lines.at(-1).line,notation_mask:b.lines.reduce((mask,f)=>mask|(f.notation_mask||0),0)};
 });
}
export function blockParts(block){
 const parts=[];let expression=null;
 for(const line of block.lines){
  const role=lineRole(line.body),scan=scanSource(line.body);
  let continuing=expression!==null&&(role==='expression'||role==='context'&&!scan.markers.length&&(expression.stack.length||/[=+*/^,\\]\s*$/.test(expression.lines.at(-1).body)||/^\s{2,}\S|^\s*[+*/^\-]/.test(line.body)));
  if(continuing&&role==='expression'&&!expression.stack.length&&!/[=+*/^,\\]\s*$/.test(expression.lines.at(-1).body))continuing=false;
  if(continuing){expression.lines.push({...line});advance(expression.stack,scan.brackets,new Set());continue;}
  expression=null;const part={kind:role==='expression'?'expression':'context',role,lines:[{...line}],stack:[]};advance(part.stack,scan.brackets,new Set());parts.push(part);if(role==='expression')expression=part;
 }
 return parts.map(({stack,...p})=>({...p,body:p.lines.map(l=>l.body).join('\n'),first:p.lines[0].line,last:p.lines.at(-1).line}));
}

// Preview only: remove an unambiguous trailing author/date citation, retaining
// it in the always-available literal source. Never split a paragraph at periods.
export function previewSource(block){
  if(block.reason==='explicit OEIS block'||block.lines.some(f=>/^\s*\||-{5}/.test(f.body)))return null;
  const source=block.body.replace(/\s+-\s+_[^_\n]+_,\s+[A-Z][a-z]{2}\s+\d{1,2}\s+\d{4}[.;]?\s*$/,'').trim();
  return source.length<=12000?source:null;
}

const GF_LABEL=/^(?:(?:O\.?\s*|E\.?\s*)?g\.?\s*f\.?)\s*:\s*/i;
export const previewLabel=source=>source.match(GF_LABEL)?.[0].trim()||'';
export function previewInput(source){
  // Retain the label separately. Never invent a generating-function variable.
  return source.replace(GF_LABEL,'').replace(/\bbinomial\s*\(/gi,'binom(');
}

export function storedFormulas(entry){
  const records=(entry.formulas||[]).map((f,index)=>{
    const expression=typeof f==='string'?f:[f.expression,f.plain,f.formula].find(v=>typeof v==='string'&&v.trim());
    if(!expression)return null;
    return {id:'SRD-01:stored:'+index,expression,latex:typeof f.latex==='string'?f.latex:'',title:typeof f.title==='string'?f.title:'Formula '+(index+1),kind:typeof f.kind==='string'?f.kind:'',note:typeof f.note==='string'?f.note:'',source:typeof f.source==='string'?f.source:''};
  }).filter(Boolean);
  if(!records.length&&typeof entry.formula==='string'&&entry.formula.trim())records.push({id:'SRD-01:stored:fallback',expression:entry.formula,latex:'',title:'Stored formula',kind:'',note:'',source:''});
  return records;
}
