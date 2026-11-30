import {formulaLibrary,associatedLabels,relatedFormulas,searchFormulas} from './sequence-formula-library.mjs';
import {mathLine} from './sequence-math.mjs';
import {enhanceMath} from './math-display.mjs';
const node=(tag,text,parent)=>{const el=document.createElement(tag);if(text!==undefined)el.textContent=text;parent?.append(el);return el;};
const link=(text,url,parent)=>{const parsed=new URL(url,location.href);if(!['http:','https:'].includes(parsed.protocol))return;const el=node('a',text,parent);el.href=parsed.href;return el;};
export function mountFormulaLibrary(root,{entries,records,onSelect,readSource}){
  const $=id=>root.querySelector('#'+id);let libraryPromise,ticket=0,page=0,matches=[];
  const library=()=>libraryPromise??=records().then(rows=>formulaLibrary(entries,rows)).catch(e=>{libraryPromise=null;throw e;});
  function card(record,parent,open=false){
    const article=node('article',undefined,parent);article.className='sfl-record';article.dataset.formulaRecord=record.record_id;
    node('h4',record.title,article);
    const metadata=node(open?'details':'div',undefined,article);if(open)node('summary','Record source and index conventions',metadata);
    node('p',record.collection+' · '+record.id+' · '+record.formulas.length+' stored representations',metadata);node('p',record.status,metadata);
    if(record.oeis.length)node('p','Declared A-number associations: '+record.oeis.join(', ')+'. Follow the record for the precise relationship.',metadata);
    const details=node(open?'div':'details',undefined,article);if(!open)node('summary','Read formulas and assumptions',details);let rendered=false;
    const render=()=>{if(rendered)return;rendered=true;for(const f of record.formulas){const formula=node('div',undefined,details);formula.dataset.relatedExpression=f.id;node('h5',f.title,formula);formula.append(mathLine(f.expression,f.latex,'sfl-expression'));if(f.note){const note=node('details',undefined,formula);node('summary','Indexing and formula notes',note);node('p',f.note,note);}if(f.source)link('Formula source',f.source,formula);}enhanceMath(details);};
    if(open)render();else details.addEventListener('toggle',()=>{if(details.open)render();});
    const button=node('button','Select '+record.id,article);button.type='button';button.onclick=()=>onSelect(record);node('span',' · ',article);link('Complete record and tools',record.url,article);
  }
  function results(){const host=$('lf-results');host.replaceChildren();for(const r of matches.slice(page,page+25))card(r,host);$('lf-previous').hidden=page===0;$('lf-more').hidden=page+25>=matches.length;$('lf-status').textContent=matches.length+' maintained formula records; showing '+(matches.length?page+1:0)+'–'+Math.min(page+25,matches.length)+'. Representations are alternatives, not a count of distinct mathematical identities.';}
  $('lf-form').hidden=false;
  async function run(){const request=++ticket,query=$('lf-query').value;$('lf-status').textContent='Searching maintained formula records…';try{const rows=await library();if(request!==ticket)return;matches=searchFormulas(rows,query);page=0;results();}catch(error){if(request===ticket)$('lf-status').textContent=error.message;}}
  const clear=()=>{matches=[];page=0;$('lf-results').replaceChildren();$('lf-previous').hidden=$('lf-more').hidden=true;};
  $('lf-form').addEventListener('submit',event=>{event.preventDefault();run();});
  $('lf-query').addEventListener('input',()=>{ticket++;clear();$('lf-status').textContent='Query changed. Search library formulas to update the results.';});
  $('lf-more').onclick=()=>{page+=25;results();$('lf-results').firstElementChild?.querySelector('button')?.focus();};$('lf-previous').onclick=()=>{page=Math.max(0,page-25);results();$('lf-results').firstElementChild?.querySelector('button')?.focus();};
  return {library,restore(query){ticket++;clear();$('lf-query').value=query;if(query.trim())run();else $('lf-status').textContent='Search our maintained formulas, parameterized families and graph constructions.';},async related(record,parent,isCurrent=()=>true){
    const rows=await library();if(!isCurrent())return;const own=rows.find(r=>r.record_id===record.record_id),labels=associatedLabels({...record,oeis:own?.oeis??record.oeis});if(!labels.length)return;
    const related=relatedFormulas(rows,labels,record.record_id),section=node('section',undefined,parent);section.className='sfl-related';node('h3','Maintained formulas',section);
    node('p',related.length?'Associated with '+labels.join(', ')+'. Each record retains its own indexing and assumptions.':'No additional maintained formula record has a declared association with '+labels.join(', ')+'. Archived text can guide the next construction or proof.',section);
    if(related.length)for(const r of related)card(r,section,true);
    if(record.collection!=='archive')for(const label of labels){const detail=node('details',undefined,section);node('summary','OEIS source leads for '+label,detail);node('p','Use these source statements to investigate and extend the library. They retain original attribution and are separate from our maintained constructions.',detail);let loading=false;detail.addEventListener('toggle',async()=>{if(!detail.open||loading)return;loading=true;const status=node('p','Loading authenticated source…',detail),host=node('div',undefined,detail);try{await readSource(label,host);status.remove();}catch(error){loading=false;host.remove();status.textContent=error.message+' Close and reopen to retry.';}});}
  }};
}
