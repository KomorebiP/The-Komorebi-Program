import {declaredWindow} from './sequence-declared-window.mjs';
self.onmessage=async({data})=>{try{self.postMessage({id:data.id,result:await declaredWindow(data.record,data.start,data.count)});}catch(e){self.postMessage({id:data.id,error:e.message});}};
