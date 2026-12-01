import test from 'node:test';import assert from 'node:assert/strict';
import {productExamples,productCalculation} from '../website/assets/sequence-product-examples.mjs';
import {recordRelations,relationExamples} from '../website/assets/sequence-record-reading.mjs';
import {relationPath,directedRelations} from '../website/assets/sequence-graph-core.mjs';
const a=['1','1','5','61','1385','50521','2702765','199360981'],c=['1','2','16','272','7936','353792','22368256','1903757312'];
function choose(n,k){let v=1n;for(let j=1;j<=k;j++)v=v*BigInt(n-j+1)/BigInt(j);return String(v);}
function example(){return {key:'SFA-07:relation:02:02',operator_type:'egf-convolution',degree_multiplier:2,input_ids:['BASE','BASE'],target_id:'TARGET',input_records:[{example_window:{offset:0,terms:[...a]}},{example_window:{offset:0,terms:[...a]}}],target_record:{example_window:{offset:0,terms:[...c]}},examples:c.map((_,n)=>({target_index:n,summands:Array.from({length:n+1},(_,k)=>({left_index:k,right_index:n-k,coefficient:choose(2*n,2*k)}))}))};}
test('a squared EGF retains both factors and the factorial binomial weight',()=>{
 const edge=example(),before=structuredClone(edge),rows=productExamples(edge);assert.equal(rows.length,8);assert.equal(rows[2].value,'16');assert.deepEqual(rows[2].terms.map(t=>t.coefficient),['1','6','1']);assert.equal(productCalculation(rows[2].terms),'a(0) × b(2) + 6 × a(1) × b(1) + a(2) × b(0)');assert.equal(productCalculation(rows[2].terms,true),'1 × 5 + 6 × 1 × 1 + 5 × 1');assert.deepEqual(edge,before);assert.deepEqual(relationExamples(edge),rows);
});
test('missing inputs, incomplete sums, altered weights, offsets and indices reject all examples',()=>{
 const changes=[e=>e.input_records.pop(),e=>e.input_records[1].example_window.offset=1,e=>e.examples.pop(),e=>e.examples[2].summands.pop(),e=>e.examples[2].summands[1].coefficient='2',e=>e.examples[2].summands[1].right_index=0,e=>e.examples[2].summands[1].left_index=0,e=>e.examples[2].target_index=1,e=>e.examples[2].target_index='2',e=>e.target_record.example_window.terms[2]='17',e=>e.input_records[1].example_window.terms[1]='2',e=>e.degree_multiplier=3,e=>e.degree_multiplier=true,e=>e.degree_multiplier=17,e=>e.examples[2].summands[1].coefficient='06',e=>e.target_record.example_window.terms[0]='-0',e=>e.operator_type='ordinary-convolution'];
 for(const change of changes){const edge=example();change(edge);assert.deepEqual(productExamples(edge),[]);}
});
test('product examples use exact integers beyond the floating-point range',()=>{
 const edge=example(),scale=900719925474099312345n;
 for(const record of edge.input_records)record.example_window.terms=record.example_window.terms.map(x=>String(BigInt(x)*scale));edge.target_record.example_window.terms=edge.target_record.example_window.terms.map(x=>String(BigInt(x)*scale*scale));assert.equal(productExamples(edge)[7].value,String(BigInt(c[7])*scale*scale));
});
test('compact symbolic calculations retain the binomial parameters',()=>{
 const row=productExamples(example())[2];assert.equal(productCalculation(row.terms,false,2),'a(0) × b(2) + binomial(4,2) × a(1) × b(1) + a(2) × b(0)');assert.equal(productCalculation(row.terms,true,2),'1 × 5 + 6 × 1 × 1 + 5 × 1');
});
function library(ids=['BASE','OTHER']){
 const edge={...example(),input_ids:ids,evidence:'EXACT',expression:'c(n)=sum binom(2n,2k)a(k)b(n-k)',latex:'c_n=\\sum_k\\binom{2n}{2k}a_kb_{n-k}',index_map:{inputs:['k','n-k'],target:'n'}};delete edge.input_records;delete edge.target_record;
 return ['BASE','OTHER','TARGET'].map(id=>({id,record_id:'R:'+id,collection:'interactive',oeis:id==='BASE'?['A000364']:[],library_relations:id==='TARGET'?[edge]:[]}));
}
test('selecting either input or the output returns the same complete typed relation',()=>{
 const rows=library();for(const row of rows){const result=recordRelations(row,rows,{});assert.equal(result.declared.length,1);assert.deepEqual(result.declared[0].input_records.map(r=>r.id),['BASE','OTHER']);}
 const square=library(['BASE','BASE']),profile=recordRelations(square[0],square,{});assert.deepEqual(profile.declared[0].input_records.map(r=>r.id),['BASE','BASE']);assert.equal(recordRelations({id:'A000364',collection:'rational',record_id:'R:OEIS'},rows,{}).declared.length,0);
});
test('missing endpoints, input maps, wrong ownership and unsupported operator types cannot add a relation',()=>{
 for(const change of [e=>e.input_ids.pop(),e=>e.input_ids[1]='MISSING',e=>e.index_map.inputs.pop(),e=>e.index_map.inputs[0]=7,e=>e.operator_type='unrecognized',e=>e.target_id='OTHER',e=>e.degree_multiplier=0]){const rows=library();change(rows[2].library_relations[0]);assert.deepEqual(recordRelations(rows[2],rows,{}).declared,[]);}
});
test('a two-input product cannot masquerade as a single-input directed path',()=>{
 const edge={key:'product',source:'A',inputs:['A','B'],target:'C',operator_type:'egf-convolution',reversible:false};assert.deepEqual(directedRelations([edge]),[]);assert.equal(relationPath([edge],'A','C'),null);assert.equal(relationPath([edge],'B','C'),null);assert.equal(relationPath([{...edge,inputs:['A','A']}],'A','C'),null);assert.equal(relationPath([{...edge,inputs:undefined}],'A','C'),null);
 const unary={key:'unary',source:'C',target:'D',reversible:true};assert.equal(relationPath([unary],'D','C').length,1);assert.equal(relationPath([edge,unary],'A','D'),null);
});
