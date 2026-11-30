/* Reading structure only. Literal source bytes and line identities are retained. Komorebi P. */
export function formulaBlocks(formulas){
  if(!Array.isArray(formulas))throw Error('Missing archived formula lines.');
  const blocks=[];let current=null,explicit=0;
  const balance=text=>{let d=0;for(const c of text){if('([{'.includes(c))d++;if(')]}'.includes(c))d--;}return d;};
  for(const [index,f] of formulas.entries()){
    if(typeof f.body!=='string'||!Number.isSafeInteger(f.line))throw Error('Invalid source line.');
    const starts=/\(Start\)/i.test(f.body),ends=/\(End\)/i.test(f.body),previous=current?.lines.at(-1);
    const adjacent=previous&&f.line===previous.line+1;
    const continued=adjacent&&(explicit>0||!starts&&(current.balance>0||/[=+*/^,\\]\s*$/.test(previous.body)||/^\s{2,}\S/.test(f.body)||/^\s*(?:From\s+_[^_]+_.*:|For\s+[^:]+:|where\s+[^:]+:)\s*$/i.test(previous.body)||/^\s*-\s+_[^_]+_,\s+[A-Z][a-z]{2}\s+\d{1,2}\s+\d{4}/.test(f.body)||/^\s*[+*/^]/.test(f.body)&&!/[.;]\s*$/.test(previous.body)));
    if(!continued){current={id:'SRD-01:block:'+f.line,lines:[],reason:starts?'explicit OEIS block':'source entry',balance:0,closed:true};blocks.push(current);}
    if(starts){explicit++;current.reason='explicit OEIS block';current.closed=false;}
    current.lines.push({...f});current.balance+=balance(f.body);
    if(ends&&explicit){explicit--;current.closed=explicit===0;}
    // A source gap ends the reading block. Never fabricate omitted non-%F lines.
    if(explicit&&formulas[index+1]?.line!==f.line+1){current.closed=false;explicit=0;}
  }
  return blocks.map(b=>({...b,body:b.lines.map(f=>f.body).join('\n'),first:b.lines[0].line,last:b.lines.at(-1).line,notation_mask:b.lines.reduce((mask,f)=>mask|(f.notation_mask||0),0)}));
}

// Segment a reading block without changing it. Expressions are syntactic
// candidates; context and citations remain visible and are never executed.
export function blockParts(block){
  const parts=[];let expression=null;
  const balance=text=>[...text].reduce((n,c)=>n+('([{'.includes(c)?1:')]}'.includes(c)?-1:0),0);
  for(const line of block.lines){
    const text=line.body.trim();
    const context=/\((?:Start|End)\)/i.test(text)||/^(?:From\s+_|For\b|where\b|with\b|Here\b|Note\b|Proof\b|Example\b|\||-{4})/i.test(text)||/^\s*-\s+_[^_]+_,/.test(line.body);
    const continuing=expression&&!context&&(expression.balance>0||/[=+*/^,\\]\s*$/.test(expression.lines.at(-1).body)||/^\s{2,}\S|^\s*[+*/^]/.test(line.body));
    if(continuing){expression.lines.push(line);expression.balance+=balance(line.body);continue;}
    expression=null;
    const kind=!context&&/(?:=|\bg\.?f\.?\b|\bSum\b|\bProduct\b)/i.test(text)?'expression':'context';
    const part={kind,lines:[line],balance:balance(line.body)};parts.push(part);if(kind==='expression')expression=part;
  }
  return parts.map(({balance,...p})=>({...p,body:p.lines.map(l=>l.body).join('\n'),first:p.lines[0].line,last:p.lines.at(-1).line}));
}

// Preview only: remove an unambiguous trailing author/date citation, retaining
// it in the always-available literal source. Never split a paragraph at periods.
export function previewSource(block){
  if(block.reason==='explicit OEIS block'||block.lines.some(f=>/^\s*\||-{5}/.test(f.body)))return null;
  const source=block.body.replace(/\s+-\s+_[^\n]+?_,\s+[A-Z][a-z]{2}\s+\d{1,2}\s+\d{4}[.;]?\s*$/,'').trim();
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
