/* One exact fraction, with the original and its check available on demand. Komorebi P. */
const node=(tag,text,parent)=>{const el=document.createElement(tag);if(text!==undefined)el.textContent=text;parent.append(el);return el;};
export function appendReductionDetails(parent,reduction){
 if(reduction?.status!=='certified'||!reduction.changed)return;
 const c=reduction.certificate,details=node('details',undefined,parent);details.dataset.modelReduction='certified';
 node('summary','Original fraction and exact equality check',details);
 node('p','A common factor was cancelled over Q. The original coefficients and index origin are retained. Exact polynomial products verify equality at every local index; no finite-prefix fit or modular cancellation is used.',details);
 node('pre','Ascending coefficients\nOriginal P: '+JSON.stringify(c.original.p)+'\nOriginal Q: '+JSON.stringify(c.original.q)+'\nCancelled G: '+JSON.stringify(c.factor)+'\nSimplified U: '+JSON.stringify(c.simplified.p)+'\nSimplified V: '+JSON.stringify(c.simplified.q)+'\nChecked: P=G*U; Q=G*V; P*V=U*Q\nLocal origin: '+c.offset,details);
 const button=node('button','Download equality certificate',details);button.type='button';button.onclick=()=>{const url=URL.createObjectURL(new Blob([JSON.stringify(c,null,2)+'\n'],{type:'application/json'})),a=document.createElement('a');a.href=url;a.download='rational-presentation-certificate.json';a.click();setTimeout(()=>URL.revokeObjectURL(url),1000);};
}
