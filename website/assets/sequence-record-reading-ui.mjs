import {recordRelations,relationExamples} from './sequence-record-reading.mjs';
import {mathLine} from './sequence-math.mjs';
import {enhanceMath} from './math-display.mjs';
import {formatNetworkMath} from './sequence-network-format.mjs';
import {productCalculation} from './sequence-product-examples.mjs';
const node=(tag,text,parent)=>{const el=document.createElement(tag);if(text!==undefined)el.textContent=text;parent?.append(el);return el;};
const kinds={riordan:'Generating-function transform',gauge:'Termwise relation',hyperedge:'Formula identity',quadratic:'Quadratic-channel relation'};
const grades={conditional_exact_ogf_identity:'Formal identity conditional on the recorded generating functions.',all_index_formula_identity:'Algebraic identity of extracted formula expressions.',all_index_formula_identity_on_tail:'Algebraic identity on the stated nonsingular tail.',exact_quadratic_algebra:'Exact algebra for the stated quadratic-channel definitions.'};
export function mountRecordReading(root,{library,network,select,selectLibrary,openRelations,connect}){
 const $=id=>root.querySelector('#'+id);let request=0;
 function windowText(window){$('uws-reading-terms').textContent=window?'Exact values from index '+window.offset+': '+window.terms.slice(0,12).join(', ')+(window.terms.length>12?' …':''):'Exact values are available in the record or its source when no stored window is supplied.';}
 return {clear(){request++;$('uws-sequence-reader').hidden=true;$('uws-reader-relations-list').replaceChildren();$('uws-reader-summary').textContent='';root.dataset.recordReaderReady='false';},window:windowText,async render(record,window,isCurrent=()=>true){
  const ticket=++request;$('uws-sequence-reader').hidden=false;windowText(window);const out=$('uws-reader-relations-list');out.replaceChildren();node('p','Loading recorded relationships…',out);
  let rows=[],libraryError;try{rows=await library();}catch(e){libraryError=e;}if(ticket!==request||!isCurrent())return;
  let data,error;try{data=await network();}catch(e){error=e;}
  if(ticket!==request||!isCurrent())return;
  const profile=recordRelations(record,rows,data),available=root.querySelectorAll('#uws-selected-formulas :is([data-stored-formula],[data-derived-formula],[data-related-expression])').length,names=new Map((data?.records||[]).map(r=>[r.id,r.name]));
  const sourceLeads=root.querySelectorAll('#uws-selected-formulas [data-contextual-formula]').length;
  $('uws-reader-summary').textContent=(available===0&&sourceLeads?'Checked source formulas':available+' available representations')+(sourceLeads?' · '+sourceLeads+' checked source leads':'')+' · '+(error?profile.declared.length+' library relationships; relationship index unavailable':(profile.edges.length+profile.declared.length)+' recorded relationships')+(libraryError?' · maintained relationships unavailable':'')+'.';
  out.replaceChildren();let shown=0;
  for(const relation of profile.declared){
    const prefix=['weighted-prefix','prefix-difference'].includes(relation.operator_type),binomial=relation.operator_type==='binomial-transform',product=relation.operator_type==='egf-convolution',weave=relation.operator_type==='interleave',section=relation.operator_type==='parity-section',multiple=product||weave,inputs=multiple?relation.input_records:[relation.source_record],targetSymbol=multiple?'c':'b';
    const article=node('article',undefined,out);article.className='uws-relation';article.dataset.libraryRelation=relation.key;
    node('h4',relation.title,article);const route=node('p',undefined,article);
    for(const [i,item] of [...inputs,relation.target_record].entries()){
      if(i)node('span',i===inputs.length?' → ':' · ',route);const a=node('a',(multiple?['a: ','b: ','c: '][i]:'')+item.title,route);a.href=item.url;a.title=item.id;
      if(selectLibrary)a.onclick=event=>{if(event.ctrlKey||event.metaKey||event.shiftKey||event.altKey)return;event.preventDefault();if(isCurrent())selectLibrary(item);};
    }
    article.append(mathLine(relation.expression,relation.latex,'uws-relation-expression'));
    node('p',multiple?'Exact identity of the linked definitions; a and b are the two inputs and c is the output.':'Exact identity of the linked library definitions; a is the source and b the target.',article);
    const action=!multiple&&connect?.(relation);if(action){const button=node('button','Calculate a causal connection',article);button.type='button';button.dataset.sequenceToolAction='connection';button.dataset.fixedSource=relation.source_record.id;button.dataset.fixedTarget=relation.target_record.id;button.onclick=()=>{if(isCurrent())action();};}
    const details=node('details',undefined,article);node('summary','Index map, assumptions and proof',details);node('p',relation.domain+' '+relation.note,details);node('p',(multiple?'Input a: '+relation.index_map.inputs[0]+'; input b: '+relation.index_map.inputs[1]:'Source index: '+relation.index_map.source)+'; target index: '+relation.index_map.target+'.',details);
    const proof=node('a','Proof and construction source',details);proof.href=relation.proof_url;
    const examples=relationExamples(relation);
    if(relation.examples?.length&&!examples.length)node('p','Worked values could not be checked against the stored records.',article);
    if(examples.length){
      const worked=node('details',undefined,article);worked.dataset.relationExamples=relation.key;node('summary','Worked values from the linked records',worked);
      node('p',(multiple?'a and b are the two inputs and c is the output.'+(product?' Each weight is binomial('+relation.degree_multiplier+'n, '+relation.degree_multiplier+'k).':''):'a is the source and b the target.')+(weave?' Each row selects the correct input and index by output parity.':section?' Each row selects the displayed even or odd source index.':prefix?' Each row evaluates the displayed weighted sum or inverse difference, including the zero boundary.':binomial?' Each row evaluates the displayed binomial transform with exact stored values.':' Each row expands the displayed generating-function product using exact stored values.')+' These finite examples illustrate the separate all-index proof.',worked);
      const region=node('div',undefined,worked);region.className='sh-scroll';region.tabIndex=0;region.setAttribute('role','region');region.setAttribute('aria-label','Worked relationship values');
      const table=node('table',undefined,region);table.className='uws-worked-table'+(product?' uws-product-table':'');node('caption','Source indices, weights and target values',table);const head=node('tr',undefined,node('thead',undefined,table));for(const label of ['n',multiple?'Input calculation':'Source calculation',targetSymbol+'(n)'])node('th',label,head).scope='col';
      const body=node('tbody',undefined,table);
      for(const row of examples){const tr=node('tr',undefined,body);node('th',String(row.index),tr).scope='row';
        const expression=values=>product?productCalculation(row.terms,values,relation.degree_multiplier):row.terms.map((t,i)=>{const c=BigInt(t.coefficient),abs=c<0n?-c:c,value=values?(BigInt(t.value)<0n?'('+t.value+')':t.value):(weave&&t.input_slot===1?'b':'a')+'('+t.index+')';return(i?(c<0n?' − ':' + '):(c<0n?'−':''))+(abs===1n?'':String(abs)+' × ')+value;}).join('')||'0';
        const cell=node('td',undefined,tr);cell.className='uws-example-calculation';node('p',expression(false),cell);
        if(product){const numeric=node('details',undefined,cell);node('summary','Expand exact calculation',numeric);node('p',expression(true),numeric);const output=node('td',undefined,tr);node('span','c('+row.index+') = ',output).className='uws-product-output-label';node('span',row.value,output);}
        else{node('p',expression(true),cell);node('td',row.value,tr);}
      }
    }
  }
  function next(){
   for(const edge of profile.edges.slice(shown,shown+6)){
    const article=node('article');out.insertBefore(article,more);article.className='uws-relation';article.dataset.recordedRelation=edge.key;
    node('h4',kinds[edge.kind]||edge.kind,article);const route=node('p',undefined,article);
    for(const [i,id] of [...edge.inputs,edge.target].entries()){
     if(i)node('span',i===edge.inputs.length?' → ':', ',route);
     const a=node('a',id,route);a.title=names.get(id)||id;a.href='sequence-library.html?model='+encodeURIComponent(id);a.onclick=event=>{if(event.ctrlKey||event.metaKey||event.shiftKey||event.altKey)return;event.preventDefault();if(isCurrent())select(id);};
    }
    const others=[...new Set([...edge.inputs,edge.target])].filter(id=>!profile.labels.includes(id));if(others.length)node('p',others.map(id=>names.get(id)||id).join(' · '),article);
    const formatted=formatNetworkMath(edge),expression=formatted.specialized||formatted;if(expression.tex)article.append(mathLine(expression.plain,expression.tex,'uws-relation-expression'));else node('p',expression.plain,article).className='uws-relation-description';
    node('p',grades[edge.evidence]||edge.evidence,article);
    const assumptions=node('details',undefined,article);node('summary','Assumptions and source',assumptions);node('p','Domain: '+edge.domain+'.',assumptions);node('p',edge.expression,assumptions);if(formatted.definition){if(formatted.definition.tex)assumptions.append(mathLine(formatted.definition.plain,formatted.definition.tex));else node('p',formatted.definition.plain,assumptions);}if(formatted.help)node('p',formatted.help,assumptions);for(const [key,value] of formatted.parameters||[])node('p',key+' = '+value,assumptions);if(Object.keys(edge.index_maps||{}).length)node('p','Exact index maps: '+JSON.stringify(edge.index_maps),assumptions);node('p','Source receipt: '+edge.source_receipt+'; proof reference: '+edge.proof_ref,assumptions);
   }
   shown=Math.min(shown+6,profile.edges.length);more.hidden=shown>=profile.edges.length;more.textContent='Show 6 more relationships ('+shown+' of '+profile.edges.length+')';enhanceMath(out);
  }
  const more=node('button','',out);more.type='button';more.onclick=next;
  if(libraryError){node('p','Maintained relationships could not load. The selected source formulas and stored values remain available.',out);const retry=node('button','Retry library relationships',out);retry.type='button';retry.onclick=()=>this.render(record,window,isCurrent);}
  if(error){node('p','The relationship index could not load. Retry to read the recorded connections.',out);const retry=node('button','Retry relationships',out);retry.type='button';retry.onclick=()=>this.render(record,window,isCurrent);}
  else if(!libraryError&&!profile.edges.length&&!profile.declared.length)node('p','No direct relationship is recorded for this selection in the curated network. Its formulas and source records above remain available; the model-connection explorer covers additional constructions.',out);
  next();out.append(more);
  if(profile.labels.length){const b=node('button','Explore further connections for '+profile.labels[0],out);b.type='button';b.onclick=()=>{if(isCurrent())openRelations(profile.labels[0]);};}
  root.dataset.recordReaderReady='true';
 }};
}
