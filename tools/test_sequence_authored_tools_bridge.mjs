import fs from 'node:fs';import assert from 'node:assert/strict';
import {authoredWindow,authoredRecordWindow} from '../website/assets/sequence-authored-core.mjs';
const fixture=JSON.parse(fs.readFileSync(0,'utf8'));let comparisons=0;
for(const row of fixture.records){const report=authoredRecordWindow(row,0,row.expected.length);assert.deepEqual(report.terms,row.expected,row.id);comparisons+=report.terms.length;}
for(const c of fixture.custom){const report=authoredWindow(c.config,c.start,c.expected.length);assert.deepEqual(report.terms,c.expected,c.name);comparisons+=report.terms.length;}
console.log(JSON.stringify({status:'PASS',records:fixture.records.length,custom_cases:fixture.custom.length,coefficient_comparisons:comparisons}));
