/* Old links retain their payloads and enter the same current interface. Komorebi P. */
export const WORKSPACE_ROUTES=Object.freeze({
  'sequence-workspace.html':'research-notebooks','sequence-compare.html':'comparison',
  'sequence-transfers.html':'transfers','sequence-research.html':'research-families',
  'sequence-connections.html':'research-graph','sequence-identify.html':'identify',
  'sequence-modular.html':'modular-dynamics','sequence-oeis.html':'oeis',
  'sequence-network.html':'sequence-network',
});
export function canonicalWorkspaceURL(href){
  const url=new URL(href),name=url.pathname.split('/').pop(),anchor=WORKSPACE_ROUTES[name];
  if(!anchor)return null;
  url.pathname=url.pathname.slice(0,-name.length)+'sequence-library.html';
  if(name==='sequence-network.html'&&url.searchParams.has('q')){
    url.searchParams.set('network',url.searchParams.get('q'));url.searchParams.delete('q');
  }
  if(!url.hash){
    const queryTasks=[['wb','comparison'],['tr-source','transfers'],['graph','research-graph'],['identify','identify'],['modular','modular-dynamics'],['notebook','research-notebooks']];
    const search=name==='sequence-workspace.html'&&['q','scope','collection','family','kind','saved','representation','status'].some(key=>url.searchParams.has(key));
    url.hash=queryTasks.find(([key])=>url.searchParams.has(key))?.[1]||(search?'library-search':anchor);
  }
  return url.href;
}
if(typeof document!=='undefined'&&document.querySelector('[data-sequence-route]')){
  const target=canonicalWorkspaceURL(location.href);
  if(target){document.querySelector('#sequence-route-target').href=target;location.replace(target);}
}
