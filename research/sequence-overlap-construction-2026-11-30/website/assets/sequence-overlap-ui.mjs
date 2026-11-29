/* SOV-01 journeys use the existing selected-pair controller. Komorebi P. */
export function mountOverlapJourneys(root){
 const card=root.querySelector('#sov01-accounting');if(!card||card.dataset.ready)return;
 const status=card.querySelector('#sov01-status');
 for(const button of card.querySelectorAll('[data-sov-pair]')){
  button.hidden=false;
  button.addEventListener('click',()=>{
   const [a,b]=button.dataset.sovPair.split(',').map(v=>'A'+v.padStart(6,'0'));
   root.querySelector('#sh-source').value=a;root.querySelector('#sh-target').value=b;
   const grammar=root.querySelector('#uws-grammar');grammar.value=button.dataset.sovGrammar;
   if(grammar.value==='modular')root.querySelector('#uws-modulus').value='900';
   root.sequenceWorkspace.show('connections',false);grammar.dispatchEvent(new Event('change'));
   status.textContent='Loaded '+a+' → '+b+' in '+(grammar.value==='modular'?'modulo 900':'the full rational union')+'.';
   const target=root.querySelector('#sh-pair-form');target.scrollIntoView({block:'start'});root.querySelector('#sh-source').focus({preventScroll:true});
  });
 }
 card.dataset.ready='true';
}
