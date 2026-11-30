/* SUT-01 keeps tail examples in the existing selected-pair workspace. */
export function mountUnionTail(root){
 const card=root.querySelector('#sut01-accounting');if(!card||card.dataset.ready)return;
 for(const button of card.querySelectorAll('[data-sut-pair]')){
  button.hidden=false;button.addEventListener('click',()=>{
   const [a,b]=button.dataset.sutPair.split(',').map(v=>'A'+v.padStart(6,'0'));
   root.querySelector('#sh-source').value=a;root.querySelector('#sh-target').value=b;
   const grammar=root.querySelector('#uws-grammar');grammar.value=button.dataset.sutScope;
   if(grammar.value==='modular')root.querySelector('#uws-modulus').value=button.dataset.sutModulus;
   root.sequenceWorkspace.show('connections',false);grammar.dispatchEvent(new Event('change'));
   card.querySelector('#sut01-status').textContent='Loaded '+a+' → '+b+' in the '+grammar.value+' scope.';
   root.querySelector('#sh-pair-form').scrollIntoView({block:'start'});root.querySelector('#sh-source').focus({preventScroll:true});
  });
 }
 card.dataset.ready='true';
}
