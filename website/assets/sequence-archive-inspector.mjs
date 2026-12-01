import {formulaBlocks,previewSource,blockParts,previewInput,previewLabel} from './sequence-formula-blocks.mjs';
import {formulaLatex,enhanceMath,clearMath} from './math-display.mjs';
/* Physical source lines retain their original text and numbering. Komorebi P. */
const node=(tag,text,parent)=>{const el=document.createElement(tag);if(text!==undefined)el.textContent=text;if(parent)parent.append(el);return el;};
const transcribe=source=>{const tex=formulaLatex(previewInput(source)),label=previewLabel(source);return tex&&label?'\\text{'+label+'}\\quad '+tex:tex;};
export function mountArchivedLines(detail,record,line,onLine,options={}){
  const suffix=options.suffix||'';
  const position=line===undefined?0:record.formulas.findIndex(f=>f.line===line);
  if(position<0)throw Error('The saved physical line is not present in this authenticated source record.');
  let start=Math.floor(position/50)*50,current=line;
  const blocks=formulaBlocks(record.formulas),reading=node('section',undefined,detail);reading.id='af-reading-blocks'+suffix;node('h3',record.id+' · connected source blocks',reading);node('p','OEIS (Start)/(End) blocks, indented lines and explicit continuations stay together. This is a reading aid; it does not infer mathematical equivalence. Original wording, attribution and physical line numbers are preserved.',reading);let blockStart=Math.floor(blocks.findIndex(b=>b.lines.some(f=>f.line===(line??record.formulas[0]?.line)))/20)*20;const blockList=node('div',undefined,reading),blockControls=node('div',undefined,reading),bp=node('button','Previous 20 blocks',blockControls),bn=node('button','Next 20 blocks',blockControls);bp.type=bn.type='button';
  const raw=node('details',undefined,detail);node('summary','Original numbered source lines',raw);const summary=node('p',undefined,raw),list=node('ol',undefined,raw);list.id='af-source-lines'+suffix;
  const controls=node('div',undefined,raw);controls.className='uws-actions';
  const previous=node('button','Previous 50 source lines',controls),next=node('button','Next 50 source lines',controls);previous.type=next.type='button';
  function focusLine(value,focus=true){
    current=value;onLine(value);for(const row of list.children){const chosen=Number(row.dataset.sourceLine)===value;row.classList.toggle('af-selected-line',chosen);if(chosen)row.setAttribute('aria-current','true');else row.removeAttribute('aria-current');}
    for(const b of blockList.children){const chosen=Number(b.dataset.firstLine)<=value&&Number(b.dataset.lastLine)>=value;b.classList.toggle('af-selected-line',chosen);if(chosen&&focus){b.focus({preventScroll:true});b.scrollIntoView({block:'center'});}}
    const row=Array.from(list.children).find(r=>Number(r.dataset.sourceLine)===value);if(row&&focus&&raw.open){row.focus({preventScroll:true});row.scrollIntoView({block:'center'});}
  }
  function renderBlocks(){
    clearMath(blockList);blockList.replaceChildren();
    for(const b of blocks.slice(blockStart,blockStart+20)){
      const article=node('article',undefined,blockList);article.className='af-formula-block';article.dataset.firstLine=b.first;article.dataset.lastLine=b.last;article.tabIndex=-1;
      node('h4','Source '+(b.first===b.last?'line '+b.first:'lines '+b.first+'–'+b.last),article);
      if(b.diagnostics.length)node('p','Source structure needs review ('+b.diagnostics.join(', ').replaceAll('_',' ')+'). Read the literal source; missing text has not been reconstructed.',article);
      const parts=node('div',undefined,article);parts.className='af-source-parts';
      for(const part of blockParts(b)){
        const section=node('section',undefined,parts);section.dataset.sourceRole=part.role;
        node('h5',({expression:'Expression',condition:'Conditions',attribution:'Attribution',context:'Context'})[part.role]+' · '+(part.first===part.last?'line '+part.first:'lines '+part.first+'–'+part.last),section);
        const literal=node('pre',part.body,section);literal.tabIndex=0;literal.setAttribute('role','region');literal.setAttribute('aria-label','Original '+part.role+' text at line '+part.first);
        const source=part.role==='expression'&&!b.diagnostics.length&&previewSource({...part,reason:'source entry'}),tex=source&&transcribe(source);
        if(tex){literal.className='sar-formula';literal.setAttribute('data-math-latex',tex);}
      }
      const full=node('details',undefined,article);node('summary','Complete literal block',full);
      const original=node('pre',b.body,full);original.className='af-block-source';original.tabIndex=0;original.setAttribute('role','region');original.setAttribute('aria-label','Original formula source lines '+b.first+' to '+b.last);
      const select=node('button','Select source line '+b.first,article);select.type='button';select.onclick=()=>focusLine(b.first);if(current>=b.first&&current<=b.last)article.classList.add('af-selected-line');
    }
    bp.disabled=blockStart===0;bn.disabled=blockStart+20>=blocks.length;enhanceMath(reading);
  }
  bp.onclick=()=>{blockStart=Math.max(0,blockStart-20);renderBlocks();blockList.firstElementChild?.focus();};bn.onclick=()=>{blockStart+=20;renderBlocks();blockList.firstElementChild?.focus();};
  function render(){
    list.replaceChildren();list.start=start+1;
    for(const formula of record.formulas.slice(start,start+50)){
      const row=node('li',undefined,list);row.dataset.sourceLine=String(formula.line);row.id='af-line-'+record.id+'-'+formula.line+suffix;row.tabIndex=-1;
      const b=node('button','Physical line '+formula.line,row);b.type='button';b.title='Select this line for saved record links';b.onclick=()=>focusLine(formula.line);
      node('p','Lexical notation mask '+formula.notation_mask,row);const literal=node('pre',formula.body,row);literal.tabIndex=0;literal.setAttribute('role','region');literal.setAttribute('aria-label','Original physical source line '+formula.line);
    }
    summary.textContent='Showing source entries '+(start+1)+'–'+Math.min(start+50,record.formulas.length)+' of '+record.formulas.length+'. Select a physical line to preserve it in links and notebooks.';
    previous.disabled=start===0;next.disabled=start+50>=record.formulas.length;
    if(current!==undefined)focusLine(current,false);
  }
  function page(delta){start+=delta;current=record.formulas[start].line;render();focusLine(current);}
  previous.onclick=()=>page(-50);next.onclick=()=>page(50);render();renderBlocks();
  return {focus(){if(current!==undefined)focusLine(current);}};
}
