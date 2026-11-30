/* SBC-01: never publish a constructed certificate before independent checking. */
import {constructBrowserOperator} from './sequence-constructor-core.mjs';
import {verifyBrowserOperator} from './sequence-constructor-checker.mjs';
export function runConstructionRequest(request){
 if(!request||!['construct','verify'].includes(request.kind))throw Error('Unsupported constructor request');
 if(request.kind==='verify'){
  const verification=verifyBrowserOperator(request.certificate,request.source,request.target);
  return {status:verification.valid?'verified':verification.unavailable?'unavailable':'rejected',verification,...(verification.valid?{certificate:request.certificate}:{reason:verification.reason})};
 }
 const result=constructBrowserOperator(request.source,request.target,request.options||{});
 if(result.status!=='constructed')return result;
 const verification=verifyBrowserOperator(result.certificate,request.source,request.target);
 if(!verification.valid)return {status:'unavailable',reason:'Independent checker rejected the generated certificate: '+verification.reason,verification,resources:result.resources};
 return {...result,verification};
}
if(typeof self!=='undefined'&&typeof self.postMessage==='function')self.onmessage=({data})=>{
 try{self.postMessage({id:data?.id,result:runConstructionRequest(data)});}
 catch(error){self.postMessage({id:data?.id,error:error instanceof Error?error.message:'Constructor worker failed'});}
};
