/* SBC-01 selected-pair construction and independent certificate checking. */
import {mathLine} from './sequence-math.mjs';
import {enhanceMath} from './math-display.mjs';
const MODEL_SHA='6ddf5cced9392db4fcda6f550727dff113cb94fbd7d84fdc926dce00319fd7a8';
const MODES=new Set(['causal','full','tail']),CAP_BYTES=2000000;
const id=value=>/^[Aa]?\d{1,6}$/.test(String(value).trim())?'A'+String(Number(String(value).trim().replace(/^a/i,''))).padStart(6,'0'):String(value).trim().toUpperCase();
const node=(tag,text,parent)=>{const n=document.createElement(tag);if(text!==undefined)n.textContent=text;if(parent)parent.append(n);return n;};
function poly(a,variable='z'){
 const terms=[];a.forEach((c,i)=>{if(c==='0')return;terms.push(c+(i?'*'+variable+(i>1?'^'+i:''):''));});return terms.join(' + ')||'0';
}
const texFraction=c=>c.includes('/')?(c.startsWith('-')?'-':'')+'\\frac{'+c.replace(/^-/,'').split('/')[0]+'}{'+c.split('/')[1]+'}':c;
function word(terms,r,corrected){
 const p=[],t=[];for(const a of terms){p.push(a.coefficient+(a.degree?'*n^'+a.degree:'')+'*a_'+a.source_lane+'(n'+(a.shift?'+'+a.shift:'')+')');t.push(texFraction(a.coefficient)+(a.degree?'n^{'+a.degree+'}':'')+'a_{'+a.source_lane+'}(n'+(a.shift?'+'+a.shift:'')+')');}
 return ['b_'+r+'(n) = '+(p.join(' + ')||'0')+(corrected?' + [z^n]E_'+r+'(z)':''),'b_{'+r+'}(n)='+ (t.join('+')||'0')+(corrected?'+[z^n]E_{'+r+'}(z)':'')];
}
export function mountBrowserConstructor(root){
 const card=root.querySelector('#sbc01-constructor');if(!card||card.dataset.ready)return;
 const $=key=>root.querySelector('#'+key),status=$('sbc01-status'),output=$('sbc01-result'),mode=$('sbc01-mode'),scope=$('uws-grammar'),source=$('sh-source'),target=$('sh-target');
 const hub=root.sequenceHub;if(!hub||!root.sequenceWorkspace)return;
 let worker=null,timer=null,rejectJob=null,ticket=0,pending=false,downloadURL=null,lastKey='',accepted=null;
 const key=()=>[id(source.value),id(target.value),scope.value,mode.value].join('|');
 function state(value,message){card.dataset.status=value;status.textContent=message;card.setAttribute('aria-busy',value==='working'?'true':'false');$('sbc01-cancel').disabled=value!=='working';}
 function stop(){ticket++;worker?.terminate();worker=null;clearTimeout(timer);timer=null;pending=false;rejectJob?.(Error('Cancelled'));rejectJob=null;}
 function clear(){accepted=null;output.replaceChildren();$('sbc01-export').hidden=true;if(downloadURL){URL.revokeObjectURL(downloadURL);downloadURL=null;}}
 function invalidate(message='Selected pair changed. Construct again for the current models.'){
  const was=pending||accepted;stop();clear();if(was)state('cancelled',message);lastKey=key();
 }
 function sync(){if(MODES.has(scope.value))mode.value=scope.value;lastKey=key();}
 function synchronizeScope(){if(scope.value!==mode.value){scope.value=mode.value;scope.dispatchEvent(new Event('change'));}lastKey=key();}
 async function models(a,b){
  if(root.sequenceWorkspace.snapshot().models_sha256!==MODEL_SHA)throw Error('This constructor uses a different pinned model dataset. Use its matching audit packet.');
  const index=await hub.index();if(!index.has(Number(a.slice(1)))||!index.has(Number(b.slice(1))))throw Error('Choose two identifiers from the archived 41,013-model cohort.');
  return Promise.all([hub.model(a),hub.model(b)]);
 }
 function submitWorker(request,myTicket){
  return new Promise((resolve,reject)=>{
   rejectJob=reject;
   worker=new Worker(new URL('./sequence-constructor-worker.mjs',import.meta.url),{type:'module'});
   timer=setTimeout(()=>{if(myTicket!==ticket)return;worker?.terminate();worker=null;timer=null;rejectJob=null;reject(Error('Time limit reached. Construction is unavailable at these bounds; this is not a mathematical exclusion.'));},20000);
   worker.onmessage=({data})=>{if(myTicket!==ticket||data.id!==myTicket)return;worker?.terminate();worker=null;clearTimeout(timer);timer=null;rejectJob=null;data.error?reject(Error(data.error)):resolve(data.result);};
   worker.onerror=()=>{if(myTicket!==ticket)return;worker?.terminate();worker=null;clearTimeout(timer);timer=null;rejectJob=null;reject(Error('The exact worker could not run. The audited membership index and portable constructor remain available.'));};
   worker.postMessage({id:myTicket,...request});
  });
 }
 function render(c,verification){
  clear();accepted=c;const a=c.source.archive_id,b=c.target.archive_id;
  node('h4',id(a)+' → '+id(b)+' · '+({causal:'regular rational multiplier',full:'four-lane full identity',tail:'four-lane tail identity'}[c.mode]),output);
  node('p','Independently checked against the loaded raw models. Source identities remain CONDITIONAL. Archived offsets: source '+c.source.offset+'; target '+c.target.offset+'. All formulas use aligned local indices.',output);
  if(c.mode==='causal'){
   const plain='H(z) = ('+poly(c.causal.numerator)+') / ('+poly(c.causal.denominator)+'); B(z) = H(z) A(z)';
   if(plain.length<4000)output.append(mathLine(plain,'', 'sbc01-rational-word'));else node('p','The complete rational multiplier is in the certificate.',output);
  }else{
   node('p',c.mode==='full'?'The source-only identities hold at every local index n ≥ 0.':'The corrected identities below hold for every n ≥ 0. The finite DATA term vanishes in all lanes for n ≥ '+c.boundary.lane_cutoff+'; a safe local sequence cutoff is '+c.boundary.safe_local_cutoff+'. The exact local cutoff for this printed word is '+c.boundary.minimal_local_cutoff+'.',output);
   node('p','Here a_j(n)=a(4n+j) and b_r(n)=b(4n+r).',output);
   for(let r=0;r<4;r++){
    const [plain,latex]=word(c.operators[r],r,c.mode==='tail');
    if(plain.length<4000)output.append(mathLine(plain,latex,'sbc01-word-'+r));else node('p','Lane '+r+' has '+c.operators[r].length+' terms. Its complete word is in the certificate.',output);
    if(c.mode==='tail'){const residual='E_'+r+'(z) = '+poly(c.residuals[r]);if(residual.length<4000)node('pre',residual,output);else node('p','The full residual polynomial for lane '+r+' is in the certificate.',output);}
   }
  }
  const details=node('details',undefined,output);node('summary','Certificate, scope and complete encoding costs',details);
  const costs=c.description_bytes;node('p','Compact UTF-8 JSON bytes: source '+costs.source.toLocaleString()+'; target '+costs.target.toLocaleString()+'; operator '+costs.operator.toLocaleString()+'; boundary DATA '+costs.boundary.toLocaleString()+'; other payload '+costs.other_payload.toLocaleString()+'. Complete payload '+costs.full_payload.toLocaleString()+'. These components are disjoint; the total includes them. No compression gain is claimed.',details);
  node('p',c.scope,details);node('p','Checker: '+verification.exactIdentities+' exact identities; '+verification.rawBoundaryChecks+' raw boundary values; raw model bindings '+(verification.bindingsChecked?'checked':'not supplied')+'.',details);
  const json=JSON.stringify(c,null,2)+'\n';if(json.length>200000)node('p','The preview below is truncated. The downloaded certificate is complete.',details);node('pre',json.slice(0,200000),details);
  downloadURL=URL.createObjectURL(new Blob([json],{type:'application/json'}));const link=$('sbc01-export');link.href=downloadURL;link.download='SBC01-'+id(a)+'-'+id(b)+'-'+c.mode+'.json';link.hidden=false;enhanceMath(output);lastKey=key();
 }
 async function construct(){
  invalidate();synchronizeScope();const myTicket=++ticket,requestKey=key();pending=true;lastKey=requestKey;state('working','Loading the selected source and target models…');
  try{
   const [a,b]=await models(id(source.value),id(target.value));if(myTicket!==ticket)return;if(key()!==requestKey){invalidate();return;}
   state('working','Constructing an exact '+mode.options[mode.selectedIndex].text+' and checking its certificate…');
   const result=await submitWorker({kind:'construct',source:a,target:b,options:{mode:mode.value,max_shift:3,max_degree:3}},myTicket);if(myTicket!==ticket)return;if(key()!==requestKey){invalidate();return;}pending=false;
   if(result.status==='constructed'&&result.verification?.valid){render(result.certificate,result.verification);state('constructed','Constructed and independently checked. This is a fixed-model identity; source binding remains CONDITIONAL.');}
   else state('unavailable',result.reason||'No accepted construction at the declared bounds. This does not negate the broader membership index.');
  }catch(error){if(myTicket===ticket){pending=false;state('unavailable',error.message);}}
 }
 async function importFile(file){
  invalidate();const myTicket=++ticket,requestKey=key();pending=true;lastKey=requestKey;state('working','Reading and checking the imported certificate…');
  try{
   if(!file)throw Error('Choose a certificate JSON file.');if(file.size>CAP_BYTES){pending=false;state('unavailable','Certificate checking is unavailable above the 2 MB file limit.');return;}
   const cert=JSON.parse(await file.text());if(myTicket!==ticket)return;
   if(cert?.schema!=='SBC01-operator-v1'||!MODES.has(cert.mode)||cert.models_sha256!==MODEL_SHA)throw Error('Certificate schema, mode or model dataset does not match this constructor.');
   const a=id(cert.source?.archive_id),b=id(cert.target?.archive_id),loaded=await models(a,b);if(myTicket!==ticket)return;if(key()!==requestKey){invalidate();return;}
   const result=await submitWorker({kind:'verify',certificate:cert,source:loaded[0],target:loaded[1]},myTicket);if(myTicket!==ticket)return;if(key()!==requestKey){invalidate();return;}pending=false;
   if(result.status!=='verified'||!result.verification?.valid){state(result.status==='unavailable'?'unavailable':'rejected',(result.status==='unavailable'?'Certificate checking unavailable: ':'Certificate rejected: ')+(result.reason||result.verification?.reason||'identity check failed'));return;}
   source.value=a;target.value=b;mode.value=cert.mode;synchronizeScope();render(cert,result.verification);state('verified','Imported certificate independently checked against the loaded models. Source identities remain CONDITIONAL.');
  }catch(error){if(myTicket===ticket){pending=false;state('rejected','Certificate could not be accepted: '+error.message);}}
 }
 $('sbc01-form').hidden=false;$('sbc01-js-note').hidden=true;$('sbc01-form').onsubmit=event=>{event.preventDefault();construct();};
 $('sbc01-cancel').onclick=()=>{invalidate('Construction cancelled. No result was accepted.');state('cancelled','Construction cancelled. No result was accepted.');};
 mode.onchange=()=>{invalidate('Constructor family changed. Construct again.');synchronizeScope();};
 scope.addEventListener('change',()=>{invalidate();sync();});for(const input of [source,target])input.addEventListener('input',()=>invalidate());
 $('sbc01-import').onchange=()=>{const file=$('sbc01-import').files?.[0];if(file)importFile(file);$('sbc01-import').value='';};
 addEventListener('hashchange',()=>{invalidate('Workspace link changed. Construct again for the restored pair.');sync();});
 const interval=setInterval(()=>{if(key()!==lastKey){invalidate();sync();}},500);addEventListener('pagehide',event=>{stop();clear();state('idle','Construct again for the selected pair.');if(!event.persisted)clearInterval(interval);});
 sync();state('idle','Choose a family, then construct an operator for the source and target above.');card.dataset.ready='true';
}
