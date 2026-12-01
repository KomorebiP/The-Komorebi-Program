/* Research archive integrity without a raw-text reading interface. Komorebi P. */
const {chromium}=require('playwright'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const base=process.argv[2],out=process.argv[3];
(async()=>{fs.mkdirSync(out,{recursive:true});const b=await chromium.launch({headless:true,...(process.platform==='win32'?{channel:'msedge'}:{})}),p=await b.newPage(),checks=[],errors=[];p.on('pageerror',e=>errors.push(e.message));
try{
 await p.goto(new URL('sequence-library.html?model=A000045',base).href);await p.locator('[data-record-reader-ready=true]').waitFor({timeout:90000});assert.equal(await p.locator('#af-form,.af-formula-block').count(),0);checks.push('normal reader has no archived-text search or literal source blocks');
 const audit=await p.evaluate(async()=>{
  const c=await import('./assets/sequence-archive-text-core.mjs'),{formulaBlocks}=await import('./assets/sequence-formula-blocks.mjs');
  const url=new URL('sequence-archive-text/manifest.json',location.href),raw=new Uint8Array(await (await fetch(url)).arrayBuffer()),m=await c.readManifest(url,await c.sha256(raw));
  let lines=0,labels=0,fibonacci,block,unsafe,missing;
  for(const shard of m.shards){const rows=await c.readShard(m,shard);labels+=rows.length;for(const r of rows){lines+=r.formulas.length;if(r.id===45)fibonacci=r.formulas.length;if(r.id===1)block=formulaBlocks(r.formulas).find(b=>b.first===63||b.line===63);if(r.id===202955)unsafe=r.offset_first;if(r.id===59095)missing=r.offset_second;}}
  return {lines,labels,shards:m.shards.length,fibonacci,block,unsafe,missing};
 });
 assert.equal(audit.lines,547653);assert.equal(audit.labels,193545);assert.equal(audit.shards,41);assert.equal(audit.fibonacci,155);assert.equal(audit.unsafe,'666262452970848504');assert.equal(audit.missing,null);checks.push('all 41 authenticated shards preserve source rows, labels and literal offsets');
 assert.ok(audit.block);assert.match(audit.block.body,/Mitch Harris/);assert.match(audit.block.body,/Bernard Schott/);assert.match(audit.block.body,/\(End\)/);checks.push('the original 32-line connected source block stays intact in the research archive');
 await p.route('**/00.json.gz',async route=>{const r=await route.fetch(),body=await r.body();body[30]^=1;await route.fulfill({response:r,body});});
 const rejected=await p.evaluate(async()=>{const c=await import('./assets/sequence-archive-text-core.mjs'),url=new URL('sequence-archive-text/manifest.json',location.href),raw=new Uint8Array(await(await fetch(url)).arrayBuffer()),m=await c.readManifest(url,await c.sha256(raw));try{await c.readShard(m,m.shards[0]);return false;}catch(e){return e.message.includes('identity mismatch');}});assert.equal(rejected,true);checks.push('mutated archive bytes fail authentication independently of the reader');
 assert.deepEqual(errors,[]);fs.writeFileSync(path.join(out,'report.json'),JSON.stringify({status:'PASS',checks,pageErrors:errors},null,2)+'\n');console.log(JSON.stringify({status:'PASS',checks:checks.length}));
}finally{await b.close();}})().catch(e=>{console.error(e);process.exitCode=1;});
