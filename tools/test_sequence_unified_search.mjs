import test from 'node:test';
import assert from 'node:assert/strict';
import {unifiedSearch} from '../website/assets/sequence-unified-search.mjs';
import {emptySearch,librarySearchCSV} from '../website/assets/sequence-library-search.mjs';
const record={id:'KSEQ-000001',title:'Fibonacci',kind:'recurrence',collection:'atlas',formula:'F(n)=F(n-1)+F(n-2)',formulas:[{kind:'recurrence',expression:'F(n-1)+F(n-2)'}],terms:['0','1','1','2','3','5'],offset:0,tags:[],status:'Known',oeis:'A000045',matches:[],url:'record.html'};
const family={...record,id:'GF-FIB',title:'Fibonacci family',collection:'generalized',terms:[],record_ids:[record.id],mode:'family',paper_refs:[]};
const metadata=[{id:'A000045',record_id:'SINS-01:rational:A000045',collection:'rational',title:'Fibonacci numbers',text:'offset zero',url:'model.html'},{id:'GRAPH-1',record_id:'SINS-01:graph:GRAPH-1',collection:'graph',title:'Complete bipartite graph',text:'edge formula',url:'graph.html'},{id:'KSEQ-000001',record_id:'SINS-01:interactive:KSEQ-000001',collection:'interactive',title:'Duplicate discovery entry',text:'Fibonacci',url:'record.html'}];
const find=(q,extra={})=>unifiedSearch([record],[family],metadata,{...emptySearch('all'),q,...extra});
test('names and shortened A-numbers search maintained, family and rational records together',()=>{
 assert.equal(find('Fibonacci').length,3);assert.deepEqual(find('A45').map(h=>h.entry.id),['A000045','KSEQ-000001','GF-FIB']);
 assert.equal(new Set(find('Fibonacci').map(h=>h.entry.collection+':'+h.entry.id)).size,3);
});
test('exact signed patterns and wildcard matching never infer terms from metadata',()=>{
 const hits=find('0,1,?,2,3');assert.equal(hits.length,1);assert.equal(hits[0].entry.id,record.id);assert.equal(hits[0].termMatch.start,0);
 assert.deepEqual(find('terms:0,1,1',{collection:'rational'}),[]);
 assert.throws(()=>find('terms:?'),/known integer/);assert.throws(()=>find('"unfinished'),/quoted/);
});
test('collection and specialized filters restrict all results with no metadata leakage',()=>{
 assert.equal(find('',{collection:'rational'}).length,1);assert.equal(find('bipartite')[0].entry.collection,'graph');
 assert.equal(find('Fibonacci',{representation:'recurrence'}).length,1);assert.equal(find('Fibonacci',{scope:'families'}).length,1);
 assert.equal(find('Fibonacci',{saved:'only'}).length,0);
});
test('combined CSV preserves collection namespaces and does not invent formula counts',()=>{
 const csv=librarySearchCSV(find(''),'all','https://example.test/');assert.match(csv,/rational/);assert.match(csv,/generalized/);assert.doesNotMatch(csv,/undefined/);
});
