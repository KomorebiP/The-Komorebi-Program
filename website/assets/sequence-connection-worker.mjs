import {inspectPair} from './sequence-rational-core.mjs';
import {inspectModularPair} from './sequence-modular-transfer-core.mjs';
import {inspectFourLanePair} from './sequence-four-lane-core.mjs';
import {modelWindow} from './sequence-workspace-core.mjs';
self.onmessage=({data})=>{try{
  const {id,kind,source,target,modulus,start,count}=data;
  const result=kind==='window'?modelWindow(source,start,count):kind==='modular'?inspectModularPair(source,target,modulus):kind==='full'||kind==='tail'?inspectFourLanePair(source,target,kind):inspectPair(source,target);
  self.postMessage({id,result});
}catch(error){self.postMessage({id:data.id,error:error.message});}};
