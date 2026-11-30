/* Physical source lines retain their original text and numbering. Komorebi P. */
const node=(tag,text,parent)=>{const el=document.createElement(tag);if(text!==undefined)el.textContent=text;if(parent)parent.append(el);return el;};
export function mountArchivedLines(detail,record,line,onLine){
  const position=line===undefined?0:record.formulas.findIndex(f=>f.line===line);
  if(position<0)throw Error('The saved physical line is not present in this authenticated source record.');
  let start=Math.floor(position/50)*50,current=line;
  const summary=node('p',undefined,detail),list=node('ol',undefined,detail);list.id='af-source-lines';
  const controls=node('div',undefined,detail);controls.className='uws-actions';
  const previous=node('button','Previous 50 source lines',controls),next=node('button','Next 50 source lines',controls);previous.type=next.type='button';
  function focusLine(value,focus=true){
    current=value;onLine(value);for(const row of list.children){const chosen=Number(row.dataset.sourceLine)===value;row.classList.toggle('af-selected-line',chosen);if(chosen)row.setAttribute('aria-current','true');else row.removeAttribute('aria-current');}
    const row=Array.from(list.children).find(r=>Number(r.dataset.sourceLine)===value);if(row&&focus){row.focus({preventScroll:true});row.scrollIntoView({block:'center'});}
  }
  function render(){
    list.replaceChildren();list.start=start+1;
    for(const formula of record.formulas.slice(start,start+50)){
      const row=node('li',undefined,list);row.dataset.sourceLine=String(formula.line);row.id='af-line-'+record.id+'-'+formula.line;row.tabIndex=-1;
      const b=node('button','Physical line '+formula.line,row);b.type='button';b.title='Select this line for saved record links';b.onclick=()=>focusLine(formula.line);
      node('p','Lexical notation mask '+formula.notation_mask,row);node('pre',formula.body,row);
    }
    summary.textContent='Showing source entries '+(start+1)+'–'+Math.min(start+50,record.formulas.length)+' of '+record.formulas.length+'. Select a physical line to preserve it in links and notebooks.';
    previous.disabled=start===0;next.disabled=start+50>=record.formulas.length;
    if(current!==undefined)focusLine(current,false);
  }
  function page(delta){start+=delta;current=record.formulas[start].line;render();focusLine(current);}
  previous.onclick=()=>page(-50);next.onclick=()=>page(50);render();
  return {focus(){if(current!==undefined)focusLine(current);}};
}
