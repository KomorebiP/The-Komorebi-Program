/* Current workspace contract; preserved UWS-01 contracts remain available. Komorebi P. */
import {workspaceState as legacyState,descriptor as legacyDescriptor,readWorkspaceLink as legacyRead} from './sequence-workspace-core.mjs';
import {archiveFilters} from './sequence-archive-search-core.mjs';
import {UNION_SCOPES} from './sequence-union-query-core.mjs';
import {readingPreferences} from './sequence-reading-options.mjs';
import {evidenceFilter} from './sequence-formula-search.mjs';
import {authoredToolState} from './sequence-authored-core.mjs';
import {formulaCalculatorState} from './sequence-formula-calculator-core.mjs';
import {fixedEndpoint} from './sequence-fixed-pairs.mjs';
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
  const union=UNION_SCOPES.includes(value.grammar),extended=['formulas','congruences'].includes(value.panel);
  if(value.toolsEnabled!==undefined&&typeof value.toolsEnabled!=='boolean')throw Error('Invalid tools toggle.');
  const authored={};for(const role of ['source','target'])if(value[role]?.collection==='interactive')authored[role]=fixedEndpoint(value[role]);
  const result=legacyState({...value,source:authored.source?null:value.source,target:authored.target?null:value.target,panel:extended?'find':value.panel,grammar:union?'causal':value.grammar,selected:selected?.collection==='archive'?null:selected,searchMode:mode==='archive'?'all':mode});
  for(const role of ['source','target'])if(authored[role])result[role]=authored[role];
  if(union)result.grammar=value.grammar;if(extended)result.panel=value.panel;result.toolsEnabled=value.toolsEnabled??(result.panel==='tools');
  if(selected?.collection==='archive'&&result.panel==='inspect')result.panel='formulas';
  if(result.panel==='find'&&mode==='archive')result.panel='formulas';
  result.selected=selected;result.searchMode=mode;result.records=records.map(descriptor);result.archive=archiveFilters(value.archive??{unit:'blocks'});
  result.sequenceQuery=value.sequenceQuery??(mode==='archive'?'':result.query);result.archiveQuery=value.archiveQuery??(mode==='archive'?result.query:'');result.sequenceSearchMode=value.sequenceSearchMode??(mode==='advanced'?'advanced':'all');
  if(typeof result.sequenceQuery!=='string'||result.sequenceQuery.length>20000||typeof result.archiveQuery!=='string'||result.archiveQuery.length>200||!['all','advanced'].includes(result.sequenceSearchMode))throw Error('Invalid saved Sequence or Formulas search.');
  result.targetFilter=value.targetFilter??'';if(typeof result.targetFilter!=='string'||result.targetFilter.length>200)throw Error('Use up to 200 characters for the saved target filter.');
  result.formulaEvidence=evidenceFilter(value.formulaEvidence??'all');
  result.formulaQuery=value.formulaQuery??'';if(typeof result.formulaQuery!=='string'||result.formulaQuery.length>200)throw Error('Use up to 200 characters for the saved library formula query.');
  result.networkQuery=value.networkQuery??'';result.networkKind=value.networkKind??'all';
  if(typeof result.networkQuery!=='string'||result.networkQuery.length>200||!['all','hyperedge','gauge','riordan','quadratic'].includes(result.networkKind))throw Error('Choose supported formula network settings.');
  result.reading=value.reading==null?null:readingPreferences(value.reading);
  if(value.searchSettings!=null){if(typeof value.searchSettings!=='object'||Array.isArray(value.searchSettings)||JSON.stringify(value.searchSettings).length>24000)throw Error('Invalid saved search settings.');result.searchSettings=structuredClone(value.searchSettings);}
  if(value.authored!=null)result.authored=authoredToolState(value.authored);
  if(value.formulaCalculator!=null)result.formulaCalculator=formulaCalculatorState(value.formulaCalculator);
  if(result.records.some(r=>!r)||new Set(result.records.map(r=>r.record_id)).size!==result.records.length)throw Error('Working-set records must have distinct typed identifiers.');
  return result;
}
export function readWorkspaceLink(href){
  const url=new URL(href),raw=new URLSearchParams(url.hash.split('?').slice(1).join('?')).get('workspace');
  if(raw){if(raw.length>40000)throw Error('Workspace link is too long.');return workspaceState(JSON.parse(raw));}
  const result=workspaceState(legacyRead(href));
  if(url.searchParams.has('union')){const scope=url.searchParams.get('union');if(!UNION_SCOPES.includes(scope))throw Error('Choose a declared union query scope.');result.grammar=scope;result.panel='connections';}
  if(url.searchParams.has('archive')){result.searchMode='archive';result.query=url.searchParams.get('archive');result.archiveQuery=result.query;result.panel='find';}
  if(url.hash.split('?')[0]==='#archived-formulas'){result.searchMode='archive';if(!result.archiveQuery)result.archiveQuery=result.query;result.panel='find';}
  if(url.searchParams.has('source-formula')){const id=url.searchParams.get('source-formula');if(!/^A\d{6}$/.test(id))throw Error('Choose a checked source A-number.');result.selected=descriptor({collection:'archive',id,record_id:'SUI-01:archive:'+id});result.formulaQuery=id;result.formulaEvidence='checked';result.panel='formulas';}
  const hash=url.hash.split('?')[0];if(['#sequence-formulas','#archived-formulas'].includes(hash)||url.searchParams.has('archive'))result.panel='formulas';if(hash==='#sequence-congruences'||result.panel==='connections'&&['modular','modular-any'].includes(result.grammar))result.panel='congruences';
  if(hash==='#sequence-network'||url.searchParams.has('network')){result.panel='connections';result.networkQuery=url.searchParams.get('network')||'';}
  if(hash==='#research-families'){result.panel='tools';result.tool='families';}
  const tools=[['wb','comparison'],['tr-source','finite'],['graph','graph'],['identify','identify'],['modular','modular'],['notebook','notebook']];
  if(!url.hash||hash==='#library-search')for(const [key,tool]of tools)if(url.searchParams.has(key)){result.panel='tools';result.tool=tool;break;}
  return workspaceState(result);
}
export function workspaceLink(href,state){const url=new URL(href);url.search='';url.hash='workspace?'+new URLSearchParams({workspace:JSON.stringify(workspaceState(state))});if(url.href.length>16000)throw Error('Export workspace JSON for a larger state.');return url.href;}
