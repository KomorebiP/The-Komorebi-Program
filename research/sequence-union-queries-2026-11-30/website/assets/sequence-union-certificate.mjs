/* Bounded union witnesses with separately verified arithmetic components. Komorebi P. */
import {UNION_SCOPES,UNION_PRIMES,MODEL_SHA256} from './sequence-union-query-core.mjs';
import {inspectFourLanePair,verifyFourLaneCertificate} from './sequence-four-lane-core.mjs';
import {inspectModularPair,verifyModularCertificate,verifyModularObstruction} from './sequence-modular-transfer-core.mjs';
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),integer=/^-?(0|[1-9]\d*)$/;
const BINDING='supplied raw P/Q models; expected catalogue hash is a citation, not authenticated membership';
function snapshot(a){if(!a||!/^A\d{6}$/.test(a.id||'')||!Number.isSafeInteger(a.offset)||![a.p,a.q].every(p=>Array.isArray(p)&&p.length>0&&p.length<=257&&p.every(x=>typeof x==='string'&&x.length<=129&&integer.test(x)))||BigInt(a.q[0])===0n)throw Error('Choose bounded regular integer P/Q models with exact archived metadata.');return {id:a.id,offset:a.offset,p:[...a.p],q:[...a.q],valuation:a.valuation};}
const bound=(a,b)=>a&&a.id===b.id&&a.offset===b.offset&&same(a.p,b.p)&&same(a.q,b.q);
const gcd=(a,b)=>{a=a<0n?-a:a;while(b)[a,b]=[b,a%b];return a;};
function excluded(a,b,p){return gcd(BigInt(a.q[0]),BigInt(p))!==1n||gcd(BigInt(b.q[0]),BigInt(p))!==1n;}
export function verifyUnionCertificate(c,source=c?.source,target=c?.target){try{
  if(c?.schema!=='SUQ-01-union-witness-v1'||!UNION_SCOPES.includes(c.scope)||c.source_identity!=='CONDITIONAL'||c.expected_models_sha256!==MODEL_SHA256||c.model_binding!==BINDING||typeof c.allowed!=='boolean'||!c.record_id?.startsWith('SUQ-01:'))return false;
  source=snapshot(source);target=snapshot(target);if(!bound(c.source,source)||!bound(c.target,target))return false;
  const rational=(item,positive)=>item?.kind==='rational'&&c.scope!=='modular-any'&&item.certificate?.mode===(c.scope==='typed-tail'?'tail':'full')&&item.certificate.predicates?.union===positive&&verifyFourLaneCertificate(item.certificate,source,target);
  const modular=(item,positive)=>UNION_PRIMES.includes(item?.modulus)&&bound(item.certificate?.source,source)&&bound(item.certificate?.target,target)&&item.certificate.modulus===item.modulus&&(positive?verifyModularCertificate(item.certificate):verifyModularObstruction(item.certificate));
  if(c.allowed)return c.witness?.kind==='rational'?rational(c.witness,true):c.witness?.kind==='modular'&&modular(c.witness,true);
  if(c.scope!=='modular-any'&&!rational(c.rational,false))return false;
  if(!Array.isArray(c.exclusions)||c.exclusions.length!==4)return false;
  return UNION_PRIMES.every((p,i)=>{const part=c.exclusions[i];return part?.modulus===p&&(part.kind==='ineligible'?excluded(source,target,p):part.kind==='modular'&&modular(part,false));});
}catch{return false;}}
export function inspectUnionPair(source,target,scope){try{
  if(!UNION_SCOPES.includes(scope))throw Error('Unsupported union scope.');source=snapshot(source);target=snapshot(target);
  const base={schema:'SUQ-01-union-witness-v1',record_id:'SUQ-01:witness:'+source.id+':'+target.id+':'+scope,scope,source,target,expected_models_sha256:MODEL_SHA256,model_binding:BINDING,source_identity:'CONDITIONAL'};
  let rational=null,unavailable=[];
  const finish=certificate=>{if(!verifyUnionCertificate(certificate,source,target))throw Error('Union component verification failed.');return {allowed:certificate.allowed,status:'certified',certificate};};
  if(scope!=='modular-any'){
    const r=inspectFourLanePair(source,target,scope==='typed-tail'?'tail':'full');
    if(r.allowed===true)return finish({...base,allowed:true,witness:{kind:'rational',certificate:r.certificate}});
    if(r.allowed===false)rational={kind:'rational',certificate:r.certificate};else unavailable.push('Rational branch: '+r.reason);
  }
  const exclusions=[];
  for(const p of UNION_PRIMES){
    if(excluded(source,target,p)){exclusions.push({kind:'ineligible',modulus:p,reason:'nonunit endpoint denominator in the archived presentation'});continue;}
    const r=inspectModularPair(source,target,p);
    if(r.allowed===true)return finish({...base,allowed:true,witness:{kind:'modular',modulus:p,certificate:r.certificate}});
    if(r.allowed===false)exclusions.push({kind:'modular',modulus:p,certificate:r.obstruction});else unavailable.push('Modulo '+p+': '+r.reason);
  }
  if(unavailable.length)return {allowed:null,status:'unavailable',reason:unavailable.join('; ')};
  return finish({...base,allowed:false,...(rational?{rational}:{}),exclusions});
}catch(error){return {allowed:null,status:'unavailable',reason:error.message};}}
