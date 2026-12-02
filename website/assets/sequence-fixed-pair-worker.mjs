/* Versioned authored fixed-model worker; historical connection worker is retained. */
import {inspectFixedPair} from './sequence-fixed-pairs.mjs';
self.onmessage=async({data})=>{try{
 if(data.kind!=='fixed-causal')throw Error('Unsupported declared-model scope.');
 const result=await inspectFixedPair(data.source,data.target);self.postMessage({id:data.id,result});
}catch(error){self.postMessage({id:data.id,error:error.message});}};
