/* Exact finite evaluation of declared authored constructions. Komorebi P. */
import {channelConfig,channelPreset,channelValues,CHANNEL_SOURCE} from './sequence-recurrence-channels-core.mjs';
import {prefixConfig,prefixPreset,prefixValues,PREFIX_SOURCE} from './sequence-prefix-sums-core.mjs';
import {interleaveConfig,interleavePreset,interleaveValues,INTERLEAVE_SOURCE} from './sequence-interleaved-core.mjs';
export const AUTHORED_LIMITS=Object.freeze({last:127,count:64,degree:8,parameter:12,digits:1000,operations:2000000});
export const AUTHORED_WEIGHTS=Object.freeze({one:'1',linear:'m+1',index:'m',square:'m²',falling:'m(m−1)',fibonacci:'Fibonacci Fₘ',lucas:'Lucas Lₘ',pell:'Pell Pₘ',period3:'1 when 3 divides m',finite2:'1, 2, then zero',mixed:'Fₘ + 2ᵐ',channels:'Fₘ on residue 0; Lₘ on residue 1'});
export const AUTHORED_SOURCE='https://github.com/KomorebiP/The-Komorebi-Program/blob/main/research/sequence-closed-forms/AUTHORED_KERNEL_CATALOGUE.md';
const weightKeys={'1':'one','m+1':'linear','m':'index','m^2':'square','m(m-1)':'falling','F_m':'fibonacci','L_m':'lucas','P_m':'pell','1 if m is divisible by 3, else 0':'period3','1 at m=0, 2 at m=1, 0 otherwise':'finite2','F_m+2^m':'mixed','F_m on residue 0; L_m on residue 1':'channels'};
function integer(v,min,max,name){if(typeof v==='string'&&/^-?(0|[1-9]\d*)$/.test(v))v=Number(v);if(!Number.isSafeInteger(v)||v<min||v>max)throw Error(name+' must be an integer from '+min+' to '+max+'.');return v;}
function coefficients(v,name,length){if(!Array.isArray(v)||v.length<1||v.length>(length||9)||length&&v.length!==length)throw Error(name+' needs '+(length?length:'1 to 9')+' integer coefficients.');return v.map(c=>integer(c,-12,12,name));}
export function authoredConfig(raw){
 if(raw?.kind==='interleave')return interleaveConfig(raw);
 if(raw?.kind==='prefix')return prefixConfig(raw);
 if(raw?.kind==='recurrence')return channelConfig(raw);
 if(!raw||typeof raw!=='object'||Array.isArray(raw))throw Error('Choose an authored construction.');
 const keys=raw.kind==='kernel'?['kind','phi','numerator','denominator']:raw.kind==='block'?['kind','d','r','q','weights','weight']:[];
 if(!keys.length||Object.keys(raw).some(k=>!keys.includes(k)))throw Error('Unknown authored construction setting.');
 if(raw.kind==='kernel'){
  const phi=coefficients(raw.phi,'Phi'),numerator=coefficients(raw.numerator??[1],'Numerator'),denominator=coefficients(raw.denominator,'Denominator');
  if(!phi[0])throw Error('Phi must have a nonzero constant coefficient.');if(denominator[0]!==1)throw Error('The denominator constant coefficient must be 1.');
  return {kind:'kernel',phi,numerator,denominator};
 }
 const d=integer(raw.d,1,8,'Block length'),r=integer(raw.r,-12,12,'r'),q=integer(raw.q,-12,12,'q'),weights=coefficients(raw.weights,'Residue weights',d),weight=raw.weight;
 if(!Object.hasOwn(AUTHORED_WEIGHTS,weight)||weight==='channels'&&d!==2)throw Error('Choose a supported block weight; Fibonacci/Lucas channels require d=2.');
 return {kind:'block',d,r,q,weights,weight};
}
export function authoredPreset(record){
 if(record?.interleave_addition)return interleavePreset(record);
 if(record?.prefix_sum_addition)return prefixPreset(record);
 if(record?.recurrence_channel_addition)return channelPreset(record);
 if(!record?.authored_kernel_addition||!/^KFOR-AK-(0[3-6]|1[2-9]|2[0-9]|3[0-2])$/.test(record.id||'')||Number(record.id.slice(-2))!==record.source_example)return null;
 const p=record.construction_parameters;if(!p)throw Error('Missing authored construction parameters.');
 return authoredConfig(p.phi?{kind:'kernel',phi:p.phi,numerator:[1],denominator:p.denominator}:{kind:'block',d:p.d,r:p.r,q:p.q,weights:p.weights,weight:weightKeys[p.block_weight]});
}
function windowBounds(start,count){start=integer(start,0,127,'Starting index');count=integer(count,1,64,'Window size');if(start+count>128)throw Error('Use indices 0 through 127.');return {start,count};}
export function authoredToolState(raw){if(!raw||typeof raw!=='object'||Array.isArray(raw)||Object.keys(raw).some(k=>!['config','start','count'].includes(k)))throw Error('Invalid saved authored calculator.');return {config:authoredConfig(raw.config),...windowBounds(raw.start,raw.count)};}
function generate(config,total){
 if(config.kind==='interleave')return interleaveValues(config,total);
 if(config.kind==='prefix')return prefixValues(config,total);
 if(config.kind==='recurrence')return channelValues(config,total);
 let operations=0;const check=v=>{if(++operations>AUTHORED_LIMITS.operations||v.toString().replace('-','').length>AUTHORED_LIMITS.digits)throw Error('Exact calculation resource limit.');return v;};
 const out=[];
 if(config.kind==='kernel'){
  const phi=config.phi.map(BigInt),num=config.numerator.map(BigInt),den=config.denominator.map(BigInt),inv=[],f=[];let power=Array(total).fill(0n);power[0]=1n;
  for(let n=0;n<total;n++){let b=n===0?1n:0n;for(let j=1;j<den.length&&j<=n;j++)b=check(b-den[j]*inv[n-j]);inv.push(b);let a=0n;for(let j=0;j<num.length&&j<=n;j++)a=check(a+num[j]*inv[n-j]);f.push(a);}
  for(let n=0;n<total;n++){
   let a=0n;for(let j=0;j<=n;j++)a=check(a+f[j]*power[n-j]);out.push(a);
   if(n+1<total){const next=Array(total).fill(0n);for(let k=0;k<total;k++)for(let j=0;j<phi.length&&j<=k;j++)next[k]=check(next[k]+phi[j]*power[k-j]);power=next;}
  }
 }else{
  const {d,r,q,weight}=config,w=config.weights.map(BigInt),fib=[0n,1n],lucas=[2n,1n],pell=[0n,1n],qp=[1n],rp=[1n],two=[1n];
  for(let m=2;m<total;m++){fib.push(check(fib[m-1]+fib[m-2]));lucas.push(check(lucas[m-1]+lucas[m-2]));pell.push(check(2n*pell[m-1]+pell[m-2]));}
  for(let m=1;m<total;m++){qp.push(check(qp[m-1]*BigInt(q)));rp.push(check(rp[m-1]*BigInt(-r)));two.push(check(2n*two[m-1]));}
  const s=(m,j)=>{const b=BigInt(m);switch(weight){case 'one':return 1n;case 'linear':return b+1n;case 'index':return b;case 'square':return b*b;case 'falling':return b*(b-1n);case 'fibonacci':return fib[m];case 'lucas':return lucas[m];case 'pell':return pell[m];case 'period3':return m%3===0?1n:0n;case 'finite2':return m===0?1n:m===1?2n:0n;case 'mixed':return fib[m]+two[m];case 'channels':return j===0?fib[m]:lucas[m];}};
  let pascal=[1n];for(let n=0;n<total;n++){let a=0n;for(let k=0;k<=n;k++){const m=Math.floor(k/d),j=k%d;a=check(a+w[j]*qp[m]*s(m,j)*pascal[m]*rp[n-k]);}out.push(a);const next=[1n];for(let j=1;j<=n;j++)next.push(check(pascal[j-1]+pascal[j]));next.push(1n);pascal=next;}
 }
 return {values:out,operations};
}
function report(config,start,count,calculation){return {schema:1,engine:'SFA-03:authored-exact',config,start,count,offset:start,integer:true,terms:calculation.values.slice(start,start+count).map(String),operations:calculation.operations,scope:'Exact integer evaluation of the displayed construction over characteristic zero. Generated parameter instances are not new catalogue records or OEIS identifications.',source:config.kind==='interleave'?INTERLEAVE_SOURCE:config.kind==='prefix'?PREFIX_SOURCE:config.kind==='recurrence'?CHANNEL_SOURCE:AUTHORED_SOURCE};}
export function authoredWindow(raw,start=0,count=24){const config=authoredConfig(raw);({start,count}=windowBounds(start,count));return report(config,start,count,generate(config,start+count));}
export function authoredRecordWindow(record,start=0,count=24){
 const config=authoredPreset(record);if(!config||record.offset!==0||!Array.isArray(record.terms)||record.terms.length!==24)throw Error('A complete authored record is required.');
 ({start,count}=windowBounds(start,count));const calc=generate(config,Math.max(start+count,24));if(calc.values.slice(0,24).map(String).some((v,n)=>v!==record.terms[n]))throw Error('Generated coefficients disagree with the stored source record.');
 return {...report(config,start,count,calc),verified_prefix:24,source_record_id:record.id,scope:'Exact values of the selected authored construction; its stored 24-term prefix was independently cross-checked before extension. No external sequence identity is inferred.'};
}
export function authoredCSV(report){if(report?.engine!=='SFA-03:authored-exact'||!Array.isArray(report.terms))throw Error('Calculate a window first.');const quote=v=>'"'+String(v).replaceAll('"','""')+'"';return ['index,exact_integer,construction',...report.terms.map((v,n)=>[report.start+n,v,JSON.stringify(report.config)].map(quote).join(','))].join('\r\n')+'\r\n';}
