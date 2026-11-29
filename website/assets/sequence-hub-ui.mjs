/* Federated discovery and exact rational inspection. Author: Komorebi P. */
(async()=>{'use strict';
const version=new URL(import.meta.url).searchParams.get('v')||'sins01';
const {inspectPair,polynomial,LIMITS}=await import('./sequence-rational-core.mjs?v='+version);
const $=s=>document.querySelector(s),label=n=>'A'+String(n).padStart(6,'0');
const normalize=v=>/^[Aa]?[0-9]{1,6}$/.test(v.trim())?Number(v.trim().replace(/^a/i,'')):NaN;
const json=async path=>{const r=await (globalThis.KomorebiReaderData?.fetch??fetch)(path+'?v='+version);if(!r.ok)throw Error('Data unavailable');return r.json();};
const root=$('[data-library]');let cohort,discoveryPromise;const shards=new Map();
const discovery=()=>discoveryPromise??=json('sequence-models/discovery.json').catch(e=>{discoveryPromise=undefined;throw e;});
const inspect=id=>{const f=$('#sh-model-form');$('#sh-model-id').value=id;f?.requestSubmit();};
if(root){root.sequenceHub={json,index,model,discovery,inspect};root.dispatchEvent(new CustomEvent('sequence:hub-ready'));}
async function index(){cohort??=json('sequence-federation/cohort.json').then(rows=>new Map(rows.map(r=>[r[0],r]))).catch(e=>{cohort=undefined;throw e;});return cohort;}
async function model(id){
  const n=normalize(id);if(!Number.isFinite(n)||!(await index()).has(n))return null;
  const bucket=String(Math.floor(n/10000)).padStart(2,'0');
  if(!shards.has(bucket))shards.set(bucket,json('sequence-models/data/'+bucket+'.json').then(rows=>new Map(rows.map(r=>[r.id,r]))).catch(e=>{shards.delete(bucket);throw e;}));
  return (await shards.get(bucket)).get(label(n));
}
function node(tag,text,parent){const el=document.createElement(tag);if(text!==undefined)el.textContent=text;if(parent)parent.append(el);return el;}
function link(text,url,parent){const a=node('a',text,parent);a.href=url;return a;}
function exportLink(text,path,parent){const a=link(text,path,parent);if(globalThis.KomorebiReaderData?.exportUrl)globalThis.KomorebiReaderData.exportUrl(path).then(url=>a.href=url).catch(()=>{});return a;}
const params=new URL(location.href).searchParams;
const form=$('#sh-pair-form');if(form){
  form.hidden=false;const s=$('#sh-source'),t=$('#sh-target'),out=$('#sh-pair-result'),detail=node('div',undefined,out.parentNode);detail.id='sh-pair-certificate';let request=0,download;
  form.addEventListener('submit',async ev=>{ev.preventDefault();if(root?.sequenceWorkspace?.handlesPair)return;const ticket=++request;detail.replaceChildren();if(download)URL.revokeObjectURL(download);out.textContent='Loading the exact cohort index…';
    try{
      const data=await index(),a=normalize(s.value),b=normalize(t.value),x=data.get(a),y=data.get(b);if(ticket!==request)return;
      if(!x||!y){out.textContent='At least one label is outside this 41,013-model rational cohort. The wider coverage census is a different population.';return;}
      const allowed=y[2]===null||(x[2]!==null&&y[2]>=x[2]),v=n=>n===null?'infinity (zero series)':String(n);
      out.textContent=`${label(a)} → ${label(b)}: ${allowed?'a regular causal rational multiplier exists':'no regular causal rational multiplier exists'} for these fixed aligned-local models. Source valuation ${v(x[2])}; target valuation ${v(y[2])}. Archived offsets: ${x[1]}, ${y[1]}. `+(a===b?'This identity pair is excluded from the nonself census. ':'')+'OEIS source identification remains CONDITIONAL. Other operator grammars are separate.';
      link('Inspect source','?model='+label(a)+'#sh-model-panel',detail);node('span',' · ',detail);link('Inspect target','?model='+label(b)+'#sh-model-panel',detail);node('span',' · ',detail);link('Link to this pair','?source='+label(a)+'&target='+label(b)+'#transfer-census',detail);
      if(!allowed)return;
      const [source,target]=await Promise.all([model(label(a)),model(label(b))]);if(ticket!==request)return;
      const result=inspectPair(source,target);
      if(result.status!=='certified'){node('p','The valuation criterion admits this pair. Explicit certificate construction is unavailable: '+result.reason+'. Browser caps: input degree '+LIMITS.degree+', '+LIMITS.inputDigits+' decimal digits per coefficient and '+LIMITS.operations+' coefficient products. This limit is not a negative mathematical result.',detail);return;}
      const c=result.certificate;node('h4','Exact causal multiplier H(x)=N(x)/D(x)',detail);node('pre','N(x) = '+polynomial(c.numerator)+'\nD(x) = '+polynomial(c.denominator),detail);
      node('p','Exact BigInt verification passed: N·P_source·Q_target = D·P_target·Q_source and D(0) ≠ 0. Thus H·A=B over Q[[x]]. The witness need not be reduced to coprime form. This check concerns these fixed models; source binding remains conditional.',detail);
      download=URL.createObjectURL(new Blob([JSON.stringify(c,null,2)+'\n'],{type:'application/json'}));const aLink=link('Download exact certificate (JSON)',download,detail);aLink.download='SINS-01-'+label(a)+'-to-'+label(b)+'.json';
    }catch{if(ticket===request)node('p','The requested data could not be loaded. Retry, or use the exact model directory and proof notes.',detail);}
  });
  if(params.has('source')&&params.has('target')){s.value=params.get('source');t.value=params.get('target');if(form.checkValidity())form.requestSubmit();}
}
const mf=$('#sh-model-form');if(mf){
  mf.hidden=false;let request=0;mf.addEventListener('submit',async ev=>{ev.preventDefault();const ticket=++request,out=$('#sh-model-output'),status=$('#sh-model-status');out.replaceChildren();status.textContent='Loading the archived model…';
    try{const r=await model($('#sh-model-id').value);if(ticket!==request)return;if(!r){status.textContent='This label is outside the 41,013-model rational cohort.';return;}
      status.textContent=r.id+' · archived offset '+r.offset+' · numerator valuation '+(r.valuation===null?'infinity (zero)':r.valuation)+' · source identity CONDITIONAL.';
      node('pre','P(x) = '+polynomial(r.p)+'\nQ(x) = '+polynomial(r.q),out);node('p','F(x)=P(x)/Q(x). Polynomial powers start at local k=0. The source sequence index is '+r.offset+'+k. Integer coefficient strings are preserved exactly; long displays are abbreviated.',out);
      const bucket=String(Math.floor(Number(r.id.slice(1))/10000)).padStart(2,'0');link('Read the static model record','sequence-models/'+bucket+'.html#'+r.id,out);node('span',' · ',out);exportLink('Full P/Q coefficient JSON','sequence-models/data/'+bucket+'.json',out);node('span',' · ',out);link('Link to this model','?model='+r.id+'#sh-model-panel',out);
      for(const [text,field] of [['Use as source','#sh-source'],['Use as target','#sh-target']]){const button=node('button',text,out);button.type='button';button.addEventListener('click',()=>{if(root?.sequenceWorkspace){root.dispatchEvent(new CustomEvent('sequence:use-model',{detail:{role:field==='#sh-source'?'source':'target',id:r.id}}));}else{$(field).value=r.id;$(field).focus();}});}
      root?.dispatchEvent(new CustomEvent('sequence:model-selected',{detail:{id:r.id}}));
    }catch{if(ticket===request)status.textContent='The model could not be loaded. Retry or use the static directory.';}
  });
  if(params.has('model')){$('#sh-model-id').value=params.get('model');if(mf.checkValidity())mf.requestSubmit();}
}
const finder=$('#sh-find-form');if(finder){
  finder.hidden=false;let records,pending=0,hits=[],shown=0;const out=$('#sh-find-results'),status=$('#sh-find-status'),more=$('#sh-find-more');
  const names={interactive:'Interactive record',generalized:'Generalized family',graph:'Graph / array formula',coverage:'Coverage admission',rational:'Rational model'};
  function show(){const until=Math.min(shown+50,hits.length);for(const r of hits.slice(shown,until)){const p=node('p',undefined,out);p.dataset.recordId=r.record_id;node('strong',names[r.collection]+' · '+r.id+' ',p);link(r.title,r.url,p);if(root?.querySelector('[data-sequence-workspace]')){const actions=node('span',undefined,p);actions.className='uws-result-actions';const b=node('button','Use in workspace',actions);b.type='button';b.addEventListener('click',()=>root.dispatchEvent(new CustomEvent('sequence:select',{detail:r})));}}shown=until;more.hidden=shown>=hits.length;more.textContent='Show 50 more ('+shown+' of '+hits.length+')';}
  finder.addEventListener('submit',async ev=>{ev.preventDefault();const ticket=++pending;status.textContent='Loading collection indexes…';out.replaceChildren();more.hidden=true;
    try{records??=discovery();const data=await records;if(ticket!==pending)return;
      const query=$('#sh-find-query').value.trim().toLowerCase(),scope=$('#sh-find-scope').value,words=query.split(/\s+/).filter(Boolean);
      hits=data.records.filter(r=>(!scope||r.collection===scope)&&(/^a\d{6}$/.test(query)?r.id.toLowerCase()===query:words.every(w=>(r.id+' '+r.title+' '+r.text).toLowerCase().includes(w))));
      hits.sort((a,b)=>(b.id.toLowerCase()===query)-(a.id.toLowerCase()===query)||a.collection.localeCompare(b.collection)||a.id.localeCompare(b.id));shown=0;
      const counts={};for(const r of hits)counts[r.collection]=(counts[r.collection]||0)+1;
      status.textContent=(hits.length?'Matching records: '+Object.entries(counts).map(([k,n])=>names[k]+' '+n.toLocaleString()).join('; '):'No matching records in these indexed collections.')+'. Archived rational names are indexed separately; P/Q source identities remain CONDITIONAL. Results are shown 50 at a time.';show();
    }catch{if(ticket===pending)status.textContent='The combined index could not be loaded. Retry or use the collection directories below.';}
  });more.addEventListener('click',show);
  if(params.has('find')){$('#sh-find-query').value=params.get('find');finder.requestSubmit();}
}
})();
