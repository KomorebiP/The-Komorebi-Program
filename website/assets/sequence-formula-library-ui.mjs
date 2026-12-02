import {formulaLibrary,associatedLabels,relatedFormulas,searchFormulas} from './sequence-formula-library.mjs';
import {checkedFormulaLibrary,searchUnifiedFormulas,evidenceFilter} from './sequence-formula-search.mjs';
import {appendContextualFormulas} from './sequence-contextual-formulas.mjs';
import {mathLine} from './sequence-math.mjs';
import {enhanceMath} from './math-display.mjs';
const node=(tag,text,parent)=>{const el=document.createElement(tag);if(text!==undefined)el.textContent=text;parent?.append(el);return el;};
const link=(text,url,parent)=>{const parsed=new URL(url,location.href);if(!['http:','https:'].includes(parsed.protocol))return;const el=node('a',text,parent);el.href=parsed.href;return el;};
export function mountFormulaLibrary(root,{entries,records,sourceRecords,onSelect}){
  const $=id=>root.querySelector('#'+id);let libraryPromise,checkedPromise,ticket=0,page=0,matches=[],counts=null;
  const checked=()=>checkedPromise??=(sourceRecords?sourceRecords():Promise.resolve({schema:1,records:[]})).then(checkedFormulaLibrary).catch(error=>{checkedPromise=null;throw error;});
  const library=()=>libraryPromise??=records().then(rows=>formulaLibrary(entries,rows)).catch(e=>{libraryPromise=null;throw e;});
  function card(record,parent,open=false){
    const article=node('article',undefined,parent);article.className='sfl-record';article.dataset.formulaRecord=record.record_id;article.dataset.formulaEvidence='maintained';
    node('h4',record.title,article);
    const metadata=node(open?'details':'div',undefined,article);if(open)node('summary','Record source and index conventions',metadata);
    node('p',record.collection+' · '+record.id+' · '+record.formulas.length+' stored representations',metadata);node('p',record.status,metadata);
    if(record.oeis.length)node('p','Declared A-number associations: '+record.oeis.join(', ')+'. Follow the record for the precise relationship.',metadata);
    const details=node(open?'div':'details',undefined,article);if(!open)node('summary','Read formulas and assumptions',details);let rendered=false;
    const render=()=>{if(rendered)return;rendered=true;for(const f of record.formulas){const formula=node('div',undefined,details);formula.dataset.relatedExpression=f.id;node('h5',f.title,formula);formula.append(mathLine(f.expression,f.latex,'sfl-expression'));if(f.note){const note=node('details',undefined,formula);node('summary','Indexing and formula notes',note);node('p',f.note,note);}if(f.source)link('Formula source',f.source,formula);}enhanceMath(details);};
    if(open)render();else details.addEventListener('toggle',()=>{if(details.open)render();});
    const button=node('button','Select '+record.id,article);button.type='button';button.onclick=()=>onSelect(record);node('span',' · ',article);link('Complete record and tools',record.url,article);
  }
  function sourceCard(record,parent){
    const article=node('article',undefined,parent);article.className='sfl-record';article.dataset.formulaRecord=record.record_id;article.dataset.formulaEvidence='checked-source';
    node('h4',record.id+' · '+record.title,article);
    const certified=record.source_leads.filter(r=>r.model).length;
    node('p',record.source_leads.length+' matching checked declaration'+(record.source_leads.length===1?'':'s')+(certified?' · '+certified+' with certified expression models':'')+'. OEIS identity CONDITIONAL.',article);
    const details=node('details',undefined,article);node('summary','Read matching formulas and conditions',details);let rendered=false;
    details.addEventListener('toggle',()=>{if(details.open&&!rendered){rendered=true;appendContextualFormulas(details,record.source_leads,{embedded:true});enhanceMath(details);}});
    const button=node('button','Select '+record.id,article);button.type='button';button.onclick=()=>onSelect(record);node('span',' · ',article);link('Open this sequence',record.url,article);
  }
  function results(){
    const host=$('lf-results');host.replaceChildren();for(const r of matches.slice(page,page+25))(r.evidence==='checked-source'?sourceCard:card)(r,host);
    $('lf-previous').hidden=page===0;$('lf-more').hidden=page+25>=matches.length;
    $('lf-status').textContent=counts.maintained_records+' maintained formula record'+(counts.maintained_records===1?'':'s')+' · '+counts.source_sequences+' checked-source sequence'+(counts.source_sequences===1?'':'s')+' ('+counts.source_declarations+' declaration'+(counts.source_declarations===1?'':'s')+'); showing '+(matches.length?page+1:0)+'–'+Math.min(page+25,matches.length)+' results. Counts describe different record types, not distinct mathematical identities.';
  }
  const clear=()=>{matches=[];counts=null;page=0;$('lf-results').replaceChildren();$('lf-previous').hidden=$('lf-more').hidden=true;$('lf-load-status').replaceChildren();};
  $('lf-form').hidden=false;
  async function run(){
    const request=++ticket,query=$('lf-query').value,filter=evidenceFilter($('lf-evidence').value);clear();$('lf-status').textContent='Searching formulas…';
    const loaded=await Promise.allSettled([filter==='checked'||filter==='certified'?Promise.resolve([]):library(),filter==='maintained'?Promise.resolve([]):checked()]);if(request!==ticket)return;
    const warning=$('lf-load-status');
    for(const [i,result] of loaded.entries())if(result.status==='rejected'){
      node('p',(i===0?'Maintained formula records':'Checked source formulas')+' could not load. Available results are shown below.',warning);
      const retry=node('button','Retry '+(i===0?'maintained formulas':'checked source formulas'),warning);retry.type='button';retry.onclick=run;
    }
    try{const found=searchUnifiedFormulas(loaded[0].status==='fulfilled'?loaded[0].value:[],loaded[1].status==='fulfilled'?loaded[1].value:[],query,filter);matches=found.records;counts=found.counts;results();}
    catch(error){if(request===ticket)$('lf-status').textContent=error.message;}
  }
  $('lf-form').addEventListener('submit',event=>{event.preventDefault();run();});
  $('lf-query').addEventListener('input',()=>{ticket++;clear();$('lf-status').textContent='Query changed. Search library formulas to update the results.';});
  $('lf-evidence').addEventListener('change',run);
  $('lf-more').onclick=()=>{page+=25;results();$('lf-results').firstElementChild?.querySelector('button')?.focus();};$('lf-previous').onclick=()=>{page=Math.max(0,page-25);results();$('lf-results').firstElementChild?.querySelector('button')?.focus();};
  return {library,restore(query,evidence='all'){ticket++;clear();$('lf-query').value=query;$('lf-evidence').value=evidenceFilter(evidence);if(query.trim()||evidence!=='all')run();else $('lf-status').textContent='Search maintained constructions and checked source formulas together.';},async related(record,parent,isCurrent=()=>true){
    const rows=await library();if(!isCurrent())return;const own=rows.find(r=>r.record_id===record.record_id),labels=associatedLabels({...record,oeis:own?.oeis??record.oeis});if(!labels.length)return;
    const related=relatedFormulas(rows,labels,record.record_id);if(!related.length)return;
    const section=node('section',undefined,parent);section.className='sfl-related';
    for(const r of related)card(r,section,true);
  }};
}
