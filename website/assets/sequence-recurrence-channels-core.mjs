/* Exact binomial transforms of declared recurrence channels. Komorebi P. */
export const CHANNEL_SOURCE='https://github.com/KomorebiP/The-Komorebi-Program/blob/main/research/sequence-closed-forms/RECURRENCE_CHANNELS.md';
export const CHANNEL_FAMILY='GF-SFA11-RECURRENCE-CHANNELS';
export const CHANNEL_DEFAULT=Object.freeze({kind:'recurrence',d:2,r:0,q:1,u:1,v:2,weights:[1,1],alpha:[0,1],beta:[1,1]});
const integer=(value,min,max,name)=>{if(typeof value==='string'&&/^-?(0|[1-9]\d*)$/.test(value))value=Number(value);if(!Number.isSafeInteger(value)||value<min||value>max)throw Error(name+' must be an integer from '+min+' through '+max+'.');return value;};
export function channelConfig(raw){
 if(!raw||typeof raw!=='object'||Array.isArray(raw)||raw.kind!=='recurrence'||Object.keys(raw).some(k=>!['kind','d','r','q','u','v','weights','alpha','beta'].includes(k)))throw Error('Choose supported recurrence-channel parameters.');
 const d=integer(raw.d,1,8,'Channel count'),r=integer(raw.r,-12,12,'r'),q=integer(raw.q,-12,12,'q'),u=integer(raw.u,-12,12,'u'),v=integer(raw.v,-12,12,'v');
 const vector=(list,name)=>{if(!Array.isArray(list)||list.length!==d)throw Error(name+' needs exactly '+d+' channel values.');return list.map(x=>integer(x,-12,12,name));};
 return {kind:'recurrence',d,r,q,u,v,weights:vector(raw.weights,'Weights'),alpha:vector(raw.alpha,'Seeds at m=0'),beta:vector(raw.beta,'Seeds at m=1')};
}
export function channelPreset(record){
 if(!record?.recurrence_channel_addition||!/^SFA11-RC-(0[1-9]|1[0-2])$/.test(record.id||'')||Number(record.id.slice(-2))!==record.source_example)return null;
 return channelConfig(record.construction_parameters);
}
export function channelValues(raw,total){
 const c=channelConfig(raw);total=integer(total,1,128,'Number of generated values');let operations=0;
 const check=v=>{if(++operations>2000000||v.toString().replace('-','').length>1000)throw Error('Exact recurrence-channel resource limit.');return v;};
 const channels=c.alpha.map((a,j)=>[BigInt(a),BigInt(c.beta[j])]),last=Math.floor((total-1)/c.d),qp=[1n],rp=[1n];
 for(let m=2;m<=last;m++)for(const h of channels)h.push(check(BigInt(c.u)*h[m-1]+BigInt(c.v)*h[m-2]));
 for(let m=1;m<total;m++){qp.push(check(qp[m-1]*BigInt(c.q)));rp.push(check(rp[m-1]*BigInt(-c.r)));}
 const input=Array.from({length:total},(_,k)=>check(BigInt(c.weights[k%c.d])*qp[Math.floor(k/c.d)]*channels[k%c.d][Math.floor(k/c.d)])),values=[];let pascal=[1n];
 for(let n=0;n<total;n++){
  let value=0n;for(let k=0;k<=n;k++)value=check(value+pascal[k]*rp[n-k]*input[k]);values.push(value);
  const next=[1n];for(let k=1;k<=n;k++)next.push(check(pascal[k-1]+pascal[k]));next.push(1n);pascal=next;
 }
 return {values,operations};
}
export function channelConnection(source,target,shift){
 try{const a=channelConfig(source),b=channelConfig(target);return Number.isSafeInteger(shift)&&shift===a.r-b.r&&JSON.stringify({...a,r:0})===JSON.stringify({...b,r:0});}catch{return false;}
}
export function binomialExamples(relation){
 const source=relation.source_record?.example_window,target=relation.target_record?.example_window,s=relation.shift;
 if(!channelConnection(relation.source_record?.channel_parameters,relation.target_record?.channel_parameters,s)||source?.offset!==0||target?.offset!==0||!Array.isArray(relation.examples)||relation.examples.length>8)return [];
 const valid=x=>typeof x==='string'&&/^(0|-?[1-9]\d*)$/.test(x)&&x.length<=1024;let seen=new Set();
 try{return relation.examples.map(row=>{
  const n=row.target_index;if(!Number.isSafeInteger(n)||n<0||n>12||seen.has(n)||!valid(target.terms[n])||!Array.isArray(row.summands)||row.summands.length!==n+1)throw Error('Invalid worked binomial row');seen.add(n);
  const terms=[];let choose=1n,value=0n;
  for(let k=0;k<=n;k++){
   const t=row.summands[k],coefficient=choose*BigInt(s)**BigInt(n-k);if(t.source_index!==k||t.coefficient!==String(coefficient)||!valid(source.terms[k]))throw Error('Invalid worked binomial coefficient');terms.push({index:k,coefficient:String(coefficient),value:source.terms[k]});value+=coefficient*BigInt(source.terms[k]);if(k<n)choose=choose*BigInt(n-k)/BigInt(k+1);
  }
  if(String(value)!==target.terms[n])throw Error('Worked binomial values disagree');return {index:n,value:String(value),terms};
 });}catch{return [];}
}
