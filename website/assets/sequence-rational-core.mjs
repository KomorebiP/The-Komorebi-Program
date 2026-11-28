/* Exact fixed-model rational certificates over Q. Author: Komorebi P. */
export const LIMITS=Object.freeze({degree:256,inputDigits:128,operations:1000000});
const integer=/^-?(?:0|[1-9][0-9]*)$/;
const trim=p=>{while(p.length>1&&p.at(-1)===0n)p.pop();return p;};
const order=p=>{const i=p.findIndex(x=>x!==0n);return i<0?null:i;};
function dense(p){
  if(!Array.isArray(p)||!p.length||p.length>LIMITS.degree+1)throw Error('certificate resource limit');
  return trim(p.map(x=>{if(typeof x!=='string'||!integer.test(x)||x.replace(/^-/,'').length>LIMITS.inputDigits)throw Error('invalid or oversized integer coefficient');return BigInt(x);}));
}
function multiply(a,b,budget){
  budget.n+=a.length*b.length;if(budget.n>LIMITS.operations)throw Error('certificate resource limit');
  const p=Array(a.length+b.length-1).fill(0n);
  for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)p[i+j]+=a[i]*b[j];return trim(p);
}
const equal=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
const strings=p=>p.map(String);
export function polynomial(p,maxTerms=40){
  const terms=[];for(let i=0;i<p.length;i++)if(p[i]!=='0'){
    if(terms.length===maxTerms)return terms.join(' + ').replaceAll('+ -','- ')+' + … (full coefficients in JSON)';
    terms.push(i===0?p[i]:p[i]+'*x'+(i===1?'':'^'+i));
  }return terms.join(' + ').replaceAll('+ -','- ')||'0';
}
export function verifyCertificate(c){
  try{
    if(c.schema!==1||c.domain!=='Q[[x]]; rational functions regular at 0')return false;
    const ps=dense(c.source.p),qs=dense(c.source.q),pt=dense(c.target.p),qt=dense(c.target.q);
    // Witness degrees can be twice the input degree. Bound separately before parsing.
    const witness=p=>{if(!Array.isArray(p)||!p.length||p.length>2*LIMITS.degree+1)throw Error('oversized witness');return trim(p.map(x=>{if(typeof x!=='string'||!integer.test(x)||x.length>2*LIMITS.inputDigits+12)throw Error('oversized witness');return BigInt(x);}));};
    const n=witness(c.numerator),d=witness(c.denominator),budget={n:0};
    if(!qs[0]||!qt[0]||!d[0])return false;
    return equal(multiply(multiply(n,ps,budget),qt,budget),multiply(multiply(d,pt,budget),qs,budget));
  }catch{return false;}
}
export function inspectPair(a,b){
  // Valuations belong to the separately validated full cohort index. Construction
  // additionally parses P/Q and checks that the index agrees with those models.
  const allowed=b.valuation===null||(a.valuation!==null&&b.valuation>=a.valuation);
  if(!allowed)return {allowed,status:'excluded',reason:'Valuation decreases, or the source is zero and the target is nonzero.'};
  try{
    const ps=dense(a.p),qs=dense(a.q),pt=dense(b.p),qt=dense(b.q),budget={n:0};
    if(!qs[0]||!qt[0]||order(ps)!==a.valuation||order(pt)!==b.valuation)throw Error('model/index mismatch');
    let n,d;
    if(b.valuation===null){n=[0n];d=[1n];}
    else{n=multiply(pt,qs,budget);d=multiply(qt,ps,budget);n=trim(n.slice(a.valuation));d=trim(d.slice(a.valuation));}
    const certificate={schema:1,domain:'Q[[x]]; rational functions regular at 0',source:{id:a.id,offset:a.offset,p:a.p,q:a.q},target:{id:b.id,offset:b.offset,p:b.p,q:b.q},numerator:strings(n),denominator:strings(d),identity:'N*P_source*Q_target = D*P_target*Q_source',source_identity:'CONDITIONAL',scope:'fixed aligned-local models; archived offsets are metadata, not an absolute-index shift'};
    if(!verifyCertificate(certificate))throw Error('certificate identity failed');
    return {allowed,status:'certified',certificate};
  }catch(error){return {allowed,status:'unavailable',reason:error.message};}
}
