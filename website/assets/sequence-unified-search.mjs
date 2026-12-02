/* One ranked search over maintained records and indexed source collections. Komorebi P. */
import {searchEntries,parseQuery,canonicalID} from './sequence-atlas-search.mjs';
import {librarySearch} from './sequence-library-search.mjs';

export const collectionNames={rational:'Archived rational model',coverage:'Coverage admission',graph:'Graph / array formula'};
const cached=new WeakMap();
function metadata(records){
  if(cached.has(records))return cached.get(records);
  const entries=records.filter(r=>collectionNames[r.collection]).map(r=>({...r,
    discoveryRecord:r,kind:collectionNames[r.collection],formula:r.text||'',recurrence:'',
    explanation:r.text||'',tags:[],terms:[],formulas:[],matches:[],offset:null,
    oeis:/^A\d{6}$/.test(r.id)?r.id:'',status:r.collection==='rational'?'CONDITIONAL source identity':'Indexed source record'}));
  cached.set(records,entries);return entries;
}
export function unifiedSearch(entries,families,records,state,saved=new Set()){
  const q=/^[Aa]\d{1,6}$/.test(state.q.trim())?canonicalID(state.q.trim()):state.q;
  const s={...state,q},specific=['kind','representation','status','hits','saved'].some(k=>s[k]);
  const external=Boolean(collectionNames[s.collection]);
  let hits=external?[]:librarySearch(entries,families,{...s,collection:s.collection==='generalized'?'':s.collection,scope:s.scope==='families'||s.collection==='generalized'?'families':'records'},saved);
  if(s.scope==='all'&&!s.collection&&!specific)hits.push(...librarySearch(entries,families,{...s,scope:'families'},saved));
  // These indexes contain metadata, not stored sequence terms. Never turn a
  // missing term match into an inferred rational-model or coverage identity.
  const hasTerms=parseQuery(q).some(group=>group.some(c=>c.field==='terms'));
  if(s.scope==='all'&&!specific&&!hasTerms&&(!s.collection||external)){
    const metadataQuery=/^A\d{6}$/.test(q)?'id:'+q:q;
    hits.push(...searchEntries(metadata(records),metadataQuery,{sort:s.sort}).filter(h=>!s.collection||h.entry.collection===s.collection));
  }
  const seen=new Set();
  hits=hits.filter(({entry:e})=>{const key=e.discoveryRecord?.record_id||e.collection+':'+e.id;if(seen.has(key))return false;seen.add(key);return true;});
  const priority=e=>e.discoveryRecord?({graph:2,coverage:3,rational:4}[e.collection]):e.collection==='generalized'?1:0;
  return hits.sort((a,b)=>s.sort==='name'?a.entry.title.localeCompare(b.entry.title)||a.entry.id.localeCompare(b.entry.id):s.sort==='id'?a.entry.id.localeCompare(b.entry.id):b.score-a.score||priority(a.entry)-priority(b.entry)||a.entry.id.localeCompare(b.entry.id));
}
