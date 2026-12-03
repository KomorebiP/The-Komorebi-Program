/* Presentation of fixed models and declared relationships. Komorebi P. */
import {associatedLabels} from './sequence-formula-library.mjs';
import {productExamples} from './sequence-product-examples.mjs';
import {binomialExamples,channelConnection} from './sequence-recurrence-channels-core.mjs';
import {prefixExamples,prefixConnection} from './sequence-prefix-sums-core.mjs';
import {interleaveExamples,interleaveConnection} from './sequence-interleaved-core.mjs';
import {simplifyRational} from './sequence-rational-reduction.mjs';
const integer=/^-?(?:0|[1-9][0-9]*)$/;
export function relationExamples(relation){
 if(['interleave','parity-section'].includes(relation.operator_type))return interleaveExamples(relation);
 if(relation.operator_type==='egf-convolution')return productExamples(relation);
 if(relation.operator_type==='binomial-transform')return binomialExamples(relation);
 if(['weighted-prefix','prefix-difference'].includes(relation.operator_type))return prefixExamples(relation);
 const source=relation.source_record?.example_window,target=relation.target_record?.example_window;
 if(!Array.isArray(relation.examples)||relation.examples.length>8||source?.offset!==0||target?.offset!==0||!Array.isArray(source.terms)||!Array.isArray(target.terms))return [];
 const valid=v=>typeof v==='string'&&integer.test(v)&&v.length<=1024;
 const targets=new Set();
 try{return relation.examples.map(row=>{
  const n=row.target_index;if(!Number.isSafeInteger(n)||n<0||n>=24||targets.has(n)||!valid(target.terms[n])||!Array.isArray(row.summands)||row.summands.length>16)throw Error('Invalid example');
  targets.add(n);const seen=new Set(),terms=row.summands.map(term=>{
   const i=term.source_index,c=term.coefficient;if(!Number.isSafeInteger(i)||i<0||i>n||seen.has(i)||!valid(c)||c.length>32||!valid(source.terms[i]))throw Error('Invalid summand');seen.add(i);
   return {index:i,coefficient:c,value:source.terms[i]};
  });
  const value=terms.reduce((sum,t)=>sum+BigInt(t.coefficient)*BigInt(t.value),0n);if(String(value)!==target.terms[n])throw Error('Example mismatch');
  return {index:n,value:String(value),terms};
 });}catch{return [];}
}
export function modelReading(original,{simplify=true}={}){
  const reduction=simplify?simplifyRational(original):{status:'not requested',changed:false,model:original},model=reduction.model;
  const valid=p=>Array.isArray(p)&&p.length>0&&p.length<=25000&&p.every(c=>typeof c==='string'&&integer.test(c)&&c.replace('-','').length<=1024);
  if(!model||!valid(model.p)||!valid(model.q)||BigInt(model.q[0])===0n||!Number.isSafeInteger(model.offset))throw Error('Invalid archived rational model.');
  const degree=p=>{let d=p.length-1;while(d>0&&BigInt(p[d])===0n)d--;return d;};
  const d=degree(model.q),start=Math.max(d,degree(model.p)+1),terms=[];
  for(let j=1;j<=d;j++)if(BigInt(model.q[j]))terms.push({lag:j,coefficient:String(-BigInt(model.q[j]))});
  function poly(p,symbol,tex=false){
    const nonzero=p.flatMap((c,j)=>BigInt(c)?[{c:BigInt(c),j}]:[]);
    if(nonzero.length>64||nonzero.some(t=>String(t.c).length>128))return {text:symbol+'(x)',explicit:false};
    const text=nonzero.map(({c,j},i)=>{const negative=c<0n,a=negative?-c:c,coefficient=j>0&&a===1n?'':String(a),power=j===0?'':j===1?'x':tex?'x^{'+j+'}':'x^'+j;return (i?(negative?' - ':' + '):(negative?'-':''))+coefficient+(coefficient&&power?(tex?'\\,':'*'):'')+power;}).join('')||'0';
    return {text,explicit:true};
  }
  const p=poly(model.p,'P'),q=poly(model.q,'Q'),pt=poly(model.p,'P',true),qt=poly(model.q,'Q',true);
  const rhs=terms.length<=12?terms.map(({lag,coefficient},i)=>{const c=BigInt(coefficient),a=c<0n?-c:c;return (i?(c<0n?' - ':' + '):(c<0n?'-':''))+(a===1n?'':String(a)+'*')+'b(k-'+lag+')';}).join('')||'0':'-sum(j=1..'+d+') q_j*b(k-j)';
  const left=model.q[0]==='1'?'b(k)':model.q[0]+'*b(k)';
  const rhsTeX=terms.length<=12?terms.map(({lag,coefficient},i)=>{const c=BigInt(coefficient),a=c<0n?-c:c;return (i?(c<0n?' - ':' + '):(c<0n?'-':''))+(a===1n?'':String(a)+'\\,')+'b(k-'+lag+')';}).join('')||'0':'-\\sum_{j=1}^{'+d+'}q_j b(k-j)';
  return {id:model.id,offset:model.offset,reduction,denominator_degree:d,homogeneous_start:start,recurrence_terms:terms,
    source_identity:'CONDITIONAL',explicit_polynomials:p.explicit&&q.explicit,
    formulas:[
      {id:'SRO-01:ogf',title:'Ordinary generating function',expression:'B(x) = ('+p.text+')/('+q.text+')',latex:'B(x)=\\frac{'+pt.text+'}{'+qt.text+'}',note:'B(x) = sum(k>=0) b(k)*x^k, with b(k) = a('+model.offset+'+k). This is the fixed model over Q, regular at x=0. Original model coefficients and origin are preserved.'},
      {id:'SRO-01:coefficients',title:'Coefficient formula',expression:'b(k) = [x^k] ('+p.text+')/('+q.text+'), k >= 0',latex:'b(k)=[x^k]\\frac{'+pt.text+'}{'+qt.text+'},\\qquad k\\geq0',note:'The coefficient index k starts at zero; the archived sequence index is '+model.offset+'+k.'},
      {id:'SRO-01:recurrence',title:'Recurrence from the generating function',expression:left+' = '+rhs+', k >= '+start,latex:(model.q[0]==='1'?'':model.q[0]+'\\,')+'b(k)='+rhsTeX+',\\qquad k\\geq'+start,note:'Here Q(x) = sum(j=0..'+d+') q_j*x^j. At every earlier local index k>=0, q_0*b(k) = p_k - sum(j=1..min('+d+',k)) q_j*b(k-j), with p_k=0 beyond P. Initial values come from this same model.'}
    ]};
}
export function recordRelations(record,library,network){
  const own=library.find(r=>r.record_id===record.record_id),labels=associatedLabels({...record,oeis:own?.oeis??record.oeis}),wanted=new Set(labels);
  const edges=(network?.edges||[]).filter(e=>wanted.has(e.target)||(e.inputs||[]).some(id=>wanted.has(id)));
  const byId=new Map(library.filter(r=>r.collection==='interactive').map(r=>[r.id,r])),declared=new Map();
  for(const owner of library)for(const edge of owner.library_relations||[]){
    const product=edge.operator_type==='egf-convolution',weave=edge.operator_type==='interleave',multiple=product||weave,ids=multiple?edge.input_ids:[edge.source_id];
    if(edge.operator_type&&!multiple&&edge.operator_type!=='binomial-transform'&&!['weighted-prefix','prefix-difference','parity-section'].includes(edge.operator_type)||!Array.isArray(ids)||ids.length!==(multiple?2:1)||ids.some(id=>typeof id!=='string'))continue;
    const inputs=ids.map(id=>byId.get(id)),source=inputs[0],target=byId.get(edge.target_id);
    if(inputs.some(r=>!r)||!target||owner.id!==edge.target_id||edge.evidence!=='EXACT'||typeof edge.key!=='string'||typeof edge.expression!=='string'||typeof edge.latex!=='string'||typeof edge.index_map?.target!=='string')continue;
    if(multiple?((product&&(!Number.isSafeInteger(edge.degree_multiplier)||edge.degree_multiplier<2||edge.degree_multiplier>16))||!Array.isArray(edge.index_map.inputs)||edge.index_map.inputs.length!==2||edge.index_map.inputs.some(x=>typeof x!=='string')):typeof edge.index_map.source!=='string')continue;
    if((weave||edge.operator_type==='parity-section')&&(!edge.key.startsWith('SFA-14:relation:')||!interleaveConnection(weave?inputs.map(r=>r.construction_parameters):source.construction_parameters,target.construction_parameters,edge.operator_type,edge.residue)))continue;
    if(edge.operator_type==='binomial-transform'&&(!edge.key.startsWith('SFA-11:relation:')||!channelConnection(source.channel_parameters,target.channel_parameters,edge.shift)))continue;
    if(['weighted-prefix','prefix-difference'].includes(edge.operator_type)&&(!edge.key.startsWith('SFA-12:relation:')||!prefixConnection(source.construction_parameters,target.construction_parameters,edge.operator_type,edge.weight)))continue;
    if(!inputs.some(r=>r.record_id===record.record_id)&&target.record_id!==record.record_id)continue;
    // Only explicit typed endpoints participate. A-number overlap never
    // promotes a library identity to an archived rational-model identity.
    if(!declared.has(edge.key))declared.set(edge.key,{...edge,source_record:source,...(multiple?{input_records:inputs}:{}),target_record:target});
  }
  return {labels,records:library.filter(r=>r.record_id===record.record_id||r.oeis.some(id=>wanted.has(id))),edges,declared:[...declared.values()]};
}
