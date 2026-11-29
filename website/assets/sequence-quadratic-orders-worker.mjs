const {classify}=await import('./sequence-quadratic-orders-core.mjs'+new URL(self.location.href).search);
self.onmessage=({data})=>{try{self.postMessage({id:data.id,result:classify(...data.parameters)});}catch(e){self.postMessage({id:data.id,error:e.message});}};
