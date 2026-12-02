import {formulaWindow} from './sequence-formula-calculator-core.mjs';
self.onmessage=async({data})=>{try{const result=await formulaWindow(data.row,data.start,data.count);self.postMessage({id:data.id,result});}catch(error){self.postMessage({id:data.id,error:error.message});}};
