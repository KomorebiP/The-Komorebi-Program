/* SFA-04 connected reading component and normal reader regression. Komorebi P. */
const {chromium}=require('playwright'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const base=process.argv[2],out=process.argv[3];
(async()=>{fs.mkdirSync(out,{recursive:true});const browser=await chromium.launch({headless:true,...(process.platform==='win32'?{channel:'msedge'}:{})});let p;const checks=[],errors=[];
try{
 p=await browser.newPage({viewport:{width:1280,height:1000}});p.on('pageerror',e=>errors.push(e.message));
 await p.goto(new URL('sequence-library.html?model=A000045',base).href);await p.locator('[data-workspace-ready=true]').waitFor({timeout:90000});await p.locator('[data-record-reader-ready=true]').waitFor({timeout:90000});
 assert.equal(await p.locator('#af-form,.af-formula-block').count(),0);assert.equal(await p.locator('[data-derived-formula]').count(),4);checks.push('normal formula reader retains maintained formulas without archived source panels');
 await p.evaluate(async()=>{
  const {mountArchivedLines}=await import(new URL('assets/sequence-archive-inspector.mjs',document.baseURI));
  const host=document.createElement('section');host.id='sfa04-context-test';document.querySelector('[data-sequence-workspace]').append(host);
  const bodies=['From _Example_: (Start)','For n >= 5:','a(n) = (n +','  1)*n/2.','- _Example_, Jan 01 2000','(End)','  b(n)=n+1. - _Example_, Jan 01 2000 for n>=5. - _Other_, Jan 01 2001','a(n)=n^2. "<img src=x onerror=alert(1)>"'];
  mountArchivedLines(host,{id:'SFA-04:fixture',formulas:bodies.map((body,i)=>({body,line:i+1,notation_mask:0}))},3,value=>window.sfa04Selected=value);
 });
 const host=p.locator('#sfa04-context-test');assert.equal(await host.locator('.af-formula-block').count(),3);assert.equal(await host.locator('img').count(),0);checks.push('End marker separates the following indented entry and source text remains inert');
 const expression=host.locator('[data-source-role=expression]').first();await expression.locator('mjx-container').waitFor({timeout:60000});
 assert.match(await expression.textContent(),/1\)\*n\/2/);assert.equal(await host.locator('[data-source-role=condition]').isVisible(),true);assert.equal(await host.locator('[data-source-role=attribution]').isVisible(),true);checks.push('continued expression typesets beside visible condition and attribution');
 assert.equal(await host.locator('.af-formula-block').nth(1).locator('[data-math-latex]').count(),0);assert.match(await host.locator('.af-formula-block').nth(1).textContent(),/for n>=5/);checks.push('a condition between citations remains visible without an unconditional math preview');
 for(const mode of ['source','typeset','both']){
  await p.locator('.uws-display-settings').evaluate(el=>el.open=true);await p.selectOption('#uws-formula-display',mode);
  assert.equal(await host.locator('[data-source-role=condition]').isVisible(),true);assert.equal(await host.locator('[data-source-role=attribution]').isVisible(),true);
  assert.equal(await expression.locator('[data-math-plain]').isVisible(),mode!=='typeset');assert.equal(await expression.locator('[data-math-tex]').isVisible(),mode!=='source');checks.push('conditions and attribution survive '+mode+' display');
 }
 const literal=host.locator('.af-block-source').first();assert.equal(await literal.isVisible(),false);await host.getByText('Complete literal block',{exact:true}).first().click();assert.equal(await literal.isVisible(),true);assert.match(await literal.textContent(),/a\(n\) = \(n \+\n  1\)\*n\/2/);checks.push('literal block is optional and preserves exact line breaks and indentation');
 await host.getByRole('button',{name:'Select source line 1',exact:true}).click();assert.equal(await p.evaluate(()=>window.sfa04Selected),1);assert.equal(await host.locator('.af-selected-line').first().getAttribute('data-first-line'),'1');checks.push('physical source selection remains available');
 for(const width of [1280,390,320]){
  await p.setViewportSize({width,height:1000});await p.evaluate(async()=>{await document.fonts.ready;await new Promise(r=>requestAnimationFrame(()=>requestAnimationFrame(r)))});
  assert.equal(await p.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1),true);await host.screenshot({path:path.join(out,'connected-context-'+width+'.png')});checks.push('connected source fits '+width+'px');
 }
 assert.deepEqual(errors,[]);fs.writeFileSync(path.join(out,'report.json'),JSON.stringify({status:'PASS',fixture:'SFA-04 synthetic source; actual deployed component',checks,pageErrors:errors},null,2)+'\n');console.log(JSON.stringify({status:'PASS',checks:checks.length}));
}catch(error){fs.writeFileSync(path.join(out,'failure.json'),JSON.stringify({error:error.stack,checks,pageErrors:errors},null,2));if(p)await p.screenshot({path:path.join(out,'failure.png')}).catch(()=>{});throw error;}finally{await browser.close();}})().catch(e=>{console.error(e);process.exitCode=1});
