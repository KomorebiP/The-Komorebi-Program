/* Current workspace contract; preserved UWS-01 contracts remain available. Komorebi P. */
import {workspaceState as legacyState,descriptor as legacyDescriptor,readWorkspaceLink as legacyRead} from './sequence-workspace-core.mjs';
import {archiveFilters} from './sequence-archive-search-core.mjs';
export {rationalDescriptor,causalTargets} from './sequence-workspace-core.mjs';
export function descriptor(value){
  if(value?.collection!=='archive')return legacyDescriptor(value);
  if(!/^A\d{6}$/.test(value.id||'')||value.record_id!=='SUI-01:archive:'+value.id||(value.record_sha256!==undefined&&!/^[0-9a-f]{64}$/.test(value.record_sha256)))throw Error('Choose a source-bound archived formula record.');
  if(value.line!==undefined&&(!Number.isSafeInteger(value.line)||value.line<0||value.line>1000000))throw Error('Choose a bounded physical source line.');
  return {collection:'archive',id:value.id,record_id:value.record_id,...(value.record_sha256?{record_sha256:value.record_sha256}:{}),...(value.line===undefined?{}:{line:value.line})};
}
export function workspaceState(value={}){
  const selected=descriptor(value.selected),records=value.records??[];
  if(!Array.isArray(records)||records.length>12)throw Error('Keep up to 12 records in a working set.');
  const mode=value.searchMode??'all';if(!['all','advanced','archive'].includes(mode))throw Error('Choose a supported search mode.');
  const result=legacyState({...value,selected:selected?.collection==='archive'?null:selected,searchMode:mode==='archive'?'all':mode});
  result.selected=selected;result.searchMode=mode;result.records=records.map(descriptor);result.archive=archiveFilters(value.archive);
  if(result.records.some(r=>!r)||new Set(result.records.map(r=>r.record_id)).size!==result.records.length)throw Error('Working-set records must have distinct typed identifiers.');
  return result;
}
export function readWorkspaceLink(href){
  const url=new URL(href),raw=new URLSearchParams(url.hash.split('?').slice(1).join('?')).get('workspace');
  if(raw){if(raw.length>40000)throw Error('Workspace link is too long.');return workspaceState(JSON.parse(raw));}
  const result=workspaceState(legacyRead(href));
  if(url.searchParams.has('archive')){result.searchMode='archive';result.query=url.searchParams.get('archive');result.panel='find';}
  if(url.hash.split('?')[0]==='#archived-formulas'){result.searchMode='archive';result.panel='find';}
  return workspaceState(result);
}
export function workspaceLink(href,state){const url=new URL(href);url.search='';url.hash='workspace?'+new URLSearchParams({workspace:JSON.stringify(workspaceState(state))});if(url.href.length>16000)throw Error('Export workspace JSON for a larger state.');return url.href;}
