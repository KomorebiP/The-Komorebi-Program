import {inspectUnionPair} from './sequence-union-certificate.mjs';
self.onmessage=({data})=>{try{self.postMessage({id:data.id,result:inspectUnionPair(data.source,data.target,data.scope)});}catch(error){self.postMessage({id:data.id,error:error.message});}};
