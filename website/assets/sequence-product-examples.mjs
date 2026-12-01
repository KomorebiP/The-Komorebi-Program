/* Exact bounded two-input EGF examples. Komorebi P. */
const integer=/^(?:0|-?[1-9][0-9]*)$/;
function binomial(n,k){k=Math.min(k,n-k);let value=1n;for(let i=1;i<=k;i++)value=value*BigInt(n-k+i)/BigInt(i);return value;}
export function productExamples(relation){
 const inputs=relation.input_records,target=relation.target_record?.example_window,N=relation.degree_multiplier;
 if(relation.operator_type!=='egf-convolution'||!Number.isSafeInteger(N)||N<2||N>16||!Array.isArray(inputs)||inputs.length!==2||!Array.isArray(relation.examples)||relation.examples.length!==8)return [];
 const windows=inputs.map(r=>r.example_window);windows.push(target);
 if(windows.some(w=>w?.offset!==0||!Array.isArray(w.terms)))return [];
 const valid=x=>typeof x==='string'&&x.length<=1024&&integer.test(x);
 try{return relation.examples.map((row,n)=>{
  if(row.target_index!==n||!Array.isArray(row.summands)||row.summands.length!==n+1||!valid(target.terms[n]))throw Error('Invalid product row');
  const terms=row.summands.map((term,k)=>{
   if(term.left_index!==k||term.right_index!==n-k||term.coefficient!==String(binomial(N*n,N*k))||!valid(windows[0].terms[k])||!valid(windows[1].terms[n-k]))throw Error('Invalid product summand');
   return {...term,left_value:windows[0].terms[k],right_value:windows[1].terms[n-k]};
  });
  const value=terms.reduce((s,t)=>s+BigInt(t.coefficient)*BigInt(t.left_value)*BigInt(t.right_value),0n);
  if(String(value)!==target.terms[n])throw Error('Product target mismatch');
  return {index:n,value:String(value),terms};
 });}catch{return [];}
}
export function productCalculation(terms,values=false,N=null){
 const value=x=>BigInt(x)<0n?'('+x+')':x;
 return terms.map(t=>(t.coefficient==='1'?'':(!values&&N?'binomial('+N*(t.left_index+t.right_index)+','+N*t.left_index+')':t.coefficient)+' × ')+(values?value(t.left_value):'a('+t.left_index+')')+' × '+(values?value(t.right_value):'b('+t.right_index+')')).join(' + ');
}
