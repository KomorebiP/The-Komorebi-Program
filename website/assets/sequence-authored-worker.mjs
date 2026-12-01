import {authoredWindow,authoredRecordWindow} from './sequence-authored-core.mjs';
self.onmessage=({data})=>{try{self.postMessage({id:data.id,result:data.record?authoredRecordWindow(data.record,data.start,data.count):authoredWindow(data.config,data.start,data.count)});}catch(e){self.postMessage({id:data.id,error:e.message});}};
