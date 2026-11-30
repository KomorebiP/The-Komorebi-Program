/* Reading structure only. Literal source bytes and line identities are retained. Komorebi P. */
export function formulaBlocks(formulas){
  if(!Array.isArray(formulas))throw Error('Missing archived formula lines.');
  const blocks=[];let current=null,explicit=0;
  const balance=text=>{let d=0;for(const c of text){if('([{'.includes(c))d++;if(')]}'.includes(c))d--;}return d;};
  for(const [index,f] of formulas.entries()){
    if(typeof f.body!=='string'||!Number.isSafeInteger(f.line))throw Error('Invalid source line.');
    const starts=/\(Start\)/i.test(f.body),ends=/\(End\)/i.test(f.body),previous=current?.lines.at(-1);
    const adjacent=previous&&f.line===previous.line+1;
    const continued=adjacent&&(explicit>0||!starts&&(current.balance>0||/[=+*/^,\\]\s*$/.test(previous.body)||/^\s{2,}\S/.test(f.body)));
    if(!continued){current={id:'SRD-01:block:'+f.line,lines:[],reason:starts?'explicit OEIS block':'source entry',balance:0,closed:true};blocks.push(current);}
    if(starts){explicit++;current.reason='explicit OEIS block';current.closed=false;}
    current.lines.push({...f});current.balance+=balance(f.body);
    if(ends&&explicit){explicit--;current.closed=explicit===0;}
    // A source gap ends the reading block. Never fabricate omitted non-%F lines.
    if(explicit&&formulas[index+1]?.line!==f.line+1){current.closed=false;explicit=0;}
  }
  return blocks.map(b=>({...b,body:b.lines.map(f=>f.body).join('\n'),first:b.lines[0].line,last:b.lines.at(-1).line}));
}

// Preview only: remove an unambiguous trailing author/date citation, retaining
// it in the always-available literal source. Never split a paragraph at periods.
export function previewSource(block){
  if(block.reason==='explicit OEIS block'||block.lines.some(f=>/^\s*\||-{5}/.test(f.body)))return null;
  const source=block.body.replace(/\s+-\s+_[^\n]+?_,\s+[A-Z][a-z]{2}\s+\d{1,2}\s+\d{4}[^\n]*$/,'').trim();
  return source.length<=12000?source:null;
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
