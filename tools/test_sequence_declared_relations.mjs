import test from 'node:test';import assert from 'node:assert/strict';
import {formulaLibrary} from '../website/assets/sequence-formula-library.mjs';
import {recordRelations} from '../website/assets/sequence-record-reading.mjs';
const source={collection:'interactive',id:'BASE',record_id:'SINS-01:interactive:BASE',title:'Base',url:'base.html',oeis:'A001405'};
const target={collection:'interactive',id:'TARGET',record_id:'SINS-01:interactive:TARGET',title:'Target',url:'target.html'};
const edge=Object.freeze({key:'SFA-02:relation:TARGET',source_id:'BASE',target_id:'TARGET',evidence:'EXACT',expression:'b(n)=a(3n)',latex:'b_n=a_{3n}',index_map:{source:'3m',target:'m'}});
function library(edges=[edge]){return formulaLibrary([{id:'BASE',formulas:[{expression:'base'}],oeis:'A001405'},{id:'TARGET',formulas:[{expression:'target'}],library_relations:edges}],[source,target]);}
test('explicit library identities retain both typed endpoints and the recorded index map',()=>{
 const rows=library(),a=recordRelations(source,rows,{}),b=recordRelations(target,rows,{});
 assert.equal(a.declared.length,1);assert.equal(b.declared.length,1);assert.equal(a.declared[0].source_record.record_id,source.record_id);assert.equal(a.declared[0].target_record.record_id,target.record_id);assert.deepEqual(a.declared[0].index_map,{source:'3m',target:'m'});assert.equal(edge.source_record,undefined);
});
test('declared A-number associations do not promote library identities to rational models',()=>{
 const rows=library(),r=recordRelations({collection:'rational',id:'A001405',record_id:'SINS-01:rational:A001405'},rows,{});
 assert.deepEqual(r.declared,[]);assert.equal(r.records.length,1);
});
test('unknown endpoints, malformed maps and wrong ownership cannot add declared identities',()=>{
 for(const e of [{...edge,source_id:'UNKNOWN'},{...edge,target_id:'OTHER'},{...edge,index_map:{}},{...edge,evidence:'COMPUTATIONAL'}])assert.deepEqual(recordRelations(target,library([e]),{}).declared,[]);
});
test('duplicate declaration keys count once and lexical mentions do not supply links',()=>{
 assert.equal(recordRelations(target,library([edge,edge]),{}).declared.length,1);
 const rows=library([]);rows[1].text='BASE A001405 b(n)=a(n)';assert.deepEqual(recordRelations(target,rows,{}).declared,[]);
});
