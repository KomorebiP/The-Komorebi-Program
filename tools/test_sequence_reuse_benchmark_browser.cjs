/* SRB-01 static benchmark, exact reporting and native-reader acceptance. */
const {chromium}=require('playwright');
const assert=require('node:assert/strict');
const fs=require('node:fs');
const path=require('node:path');
const crypto=require('node:crypto');

const base=process.argv[2]||'http://127.0.0.1:8859/';
const out=path.resolve(process.argv[3]||'reuse-benchmark-browser');
if(fs.existsSync(out)&&fs.readdirSync(out).some(name=>!['stdout.txt','stderr.txt'].includes(name)||fs.statSync(path.join(out,name)).size!==0)){
  console.error('Refusing to overwrite existing benchmark browser evidence; choose a new output directory.');process.exit(1);
}
fs.mkdirSync(out,{recursive:true});
const checks=[],errors=[],downloads=[],constructorRequests=[];
const report={status:'running',base_url:base,command:process.argv.slice(),checks,pageErrors:errors,downloads,constructorWorkerRequests:constructorRequests,widths:[]};
const writeReport=()=>fs.writeFileSync(path.join(out,'report.json'),JSON.stringify(report,null,2)+'\n');
const hash=raw=>crypto.createHash('sha256').update(raw).digest('hex');
const prefixes=[1,8,32,128,256,512];
const contexts=['standalone','source-preloaded'];
const costFields=['sources','bank','targets','tasks','other_envelope','bundle_bytes','support_bytes','common_input_bytes','complete_logical_bytes'];

function numeric(text){
  const value=String(text).trim().replaceAll('−','-');
  assert.match(value,/^[+-]?[0-9][0-9,]*$/,'expected a displayed integer, got '+value);
  const number=Number(value.replaceAll(',',''));assert.equal(Number.isSafeInteger(number),true);return number;
}
async function settled(page){
  await page.evaluate(async()=>{
    await window.MathJax?.startup?.promise;await window.KomorebiMath?.ready;
    await document.fonts.ready;
    await new Promise(resolve=>requestAnimationFrame(()=>requestAnimationFrame(resolve)));
  });
}
async function ready(page){
  await page.locator('#sbc01-constructor[data-ready=true]').waitFor({state:'attached',timeout:90000});
  await page.locator('[data-library][data-library-ready=true]').waitFor({state:'attached',timeout:90000});
  await settled(page);
}
function observe(page){
  page.on('pageerror',error=>errors.push({url:page.url(),message:error.message}));
  page.on('request',request=>{if(/\/sequence-constructor-worker\.mjs(?:\?|$)/.test(request.url()))constructorRequests.push(request.url());});
}
async function rows(table){
  return table.locator('tbody tr').evaluateAll(elements=>elements.map(row=>Array.from(row.cells,cell=>cell.textContent.trim())));
}
async function openDetails(details){
  if(!await details.evaluate(element=>element.open))await details.locator(':scope>summary').click();
  assert.equal(await details.evaluate(element=>element.open),true);
}
async function nativeJSON(page,link,name,metadata){
  const [download]=await Promise.all([page.waitForEvent('download'),link.click()]);
  const target=path.join(out,name);await download.saveAs(target);
  const raw=fs.readFileSync(target),sha256=hash(raw);
  assert.equal(sha256,metadata.benchmark_sha256,'native download differs from the declared benchmark bytes');
  assert.equal(raw.length,metadata.benchmark_bytes);
  downloads.push({file:name,bytes:raw.length,sha256,url:download.url()});
  return JSON.parse(raw.toString('utf8'));
}

(async()=>{
  let browser,page;
  try{
    browser=await chromium.launch({headless:true,...(process.platform==='win32'?{channel:'msedge'}:{})});
    const context=await browser.newContext({viewport:{width:1280,height:1000},reducedMotion:'reduce'});
    page=await context.newPage();observe(page);
    await page.goto(new URL('sequence-library.html#srb01-benchmark',base).href);await ready(page);
    const card=page.locator('#srb01-benchmark');
    assert.equal(await card.evaluate(element=>element.tagName),'DETAILS');
    assert.equal(await card.evaluate(element=>element.open),true);
    assert.equal(await page.locator('[data-uws-panel=connections]').isVisible(),true);
    assert.deepEqual(await page.locator('[data-uws-panel]:visible').evaluateAll(nodes=>nodes.map(n=>n.dataset.uwsPanel)),['find','formulas','connections','congruences']);assert.equal(await page.locator('[data-uws-panel=tools]').isVisible(),false);
    assert.equal(await card.locator('.srb-context').count(),2);
    assert.equal(await card.locator('.srb-cost-details[open]').count(),0);
    checks.push('deep link reveals Connections and opens the native benchmark disclosure after full bootstrap readiness');

    const expectedTotals={standalone:[512,134535,157059,-22524],'source-preloaded':[512,143334,165858,-22524]};
    for(const name of contexts){
      const section=card.locator('[data-srb-context="'+name+'"]');
      const displayed=await rows(section.locator(':scope>.srb-scroll table'));
      assert.deepEqual(displayed.map(row=>numeric(row[0])),prefixes);
      assert.deepEqual(displayed.at(-1).map(numeric),expectedTotals[name]);
      for(const row of displayed){const numbers=row.map(numeric);assert.equal(numbers[1]-numbers[2],numbers[3]);assert.equal(numbers[3],-22524);}
    }
    checks.push('both six-prefix tables show exact complete logical totals and the measured negative savings');

    const text=await card.textContent();
    assert.match(text,/frozen eight-entry signed-advance subset of the historical 56-operator bank/);
    assert.match(text,/full-index fixed-model maps over Q/);
    assert.match(text,/0 matched, 512 had no exact match in the eight-word grammar, and 0 were unavailable/);
    assert.match(text,/Negative savings mean the bank encoding costs more/);
    assert.match(text,/Source identity remains CONDITIONAL/);assert.match(text,/this edition adds no OEIS labels/);
    assert.match(text,/do not establish unrestricted compression/);
    assert.equal(await card.locator('button,input,select,textarea').count(),0);
    checks.push('null-result language is scoped to eight words and fixed models, with no bank application controls');

    const metadataResponse=await context.request.get(new URL('sequence-reuse/archive.json',base).href);
    assert.equal(metadataResponse.ok(),true);const metadata=await metadataResponse.json();
    assert.equal(metadata.edition,'SRB-01');assert.match(metadata.benchmark_sha256,/^[0-9a-f]{64}$/);
    const benchmark=await nativeJSON(page,card.getByRole('link',{name:'Complete benchmark results (JSON)',exact:true}),'benchmark.json',metadata);
    assert.equal(benchmark.schema,'SRB01-benchmark-v1');assert.equal(benchmark.status,'PASS');
    assert.equal(benchmark.source_identity,'CONDITIONAL');assert.equal(benchmark.new_oeis_labels,0);
    assert.equal(benchmark.summary.bank_size,8);assert.equal(benchmark.summary.heldout_tasks,512);
    assert.equal(benchmark.summary.heldout_outcomes.matched,0);assert.equal(benchmark.summary.heldout_outcomes.no_match,512);assert.equal(benchmark.summary.heldout_outcomes.unavailable,0);
    report.benchmark_sha256=metadata.benchmark_sha256;
    checks.push('native results download matches its declared SHA-256, byte count and exact report schema');

    let costRows=0,outcomeRows=0;
    for(const name of contexts){
      const section=card.locator('[data-srb-context="'+name+'"]'),details=section.locator('.srb-cost-details');
      await openDetails(details);
      const costTable=details.locator(':scope>.srb-scroll').nth(0).locator('table');
      const displayed=await rows(costTable);assert.equal(displayed.length,12);
      for(const row of displayed){
        assert.equal(row.length,11);const prefix=numeric(row[0]),profile=row[1]==='Literal'?'literal':'bank';
        assert.ok(['Literal','Eight-word bank'].includes(row[1]));
        const measured=benchmark.prefixes.find(item=>item.context===name&&item.prefix===prefix);assert.ok(measured);
        const numbers=row.slice(2).map(numeric);
        assert.deepEqual(numbers,costFields.map(field=>measured[profile][field]));
        assert.equal(numbers.slice(0,5).reduce((sum,value)=>sum+value,0),numbers[5]);
        assert.equal(numbers[5]+numbers[6]+numbers[7],numbers[8]);costRows++;
      }
      const outcomes=await rows(details.locator(':scope>.srb-scroll').nth(1).locator('table'));assert.equal(outcomes.length,6);
      for(const row of outcomes){
        const values=row.map(numeric),measured=benchmark.prefixes.find(item=>item.context===name&&item.prefix===values[0]);
        assert.deepEqual(values,[measured.prefix,measured.matched_tasks,measured.unique_targets,measured.encoded_targets,measured.literal_fallbacks,measured.source_references,measured.unique_sources,measured.preloaded_sources,measured.unused_operators.length,measured.restoration_bytes]);
        assert.equal(values[3]+values[4]+values[5],values[2]);assert.equal(values[3],0);outcomeRows++;
      }
      assert.match(await details.textContent(),/Restoration DATA bytes are already charged inside the target entries/);
    }
    assert.equal(costRows,24);report.disjoint_rows_checked=costRows;
    checks.push('all 24 displayed encoding rows match JSON and satisfy disjoint bundle and complete cost sums');
    assert.equal(outcomeRows,12);report.outcome_rows_checked=outcomeRows;
    checks.push('12 outcome rows distinguish unique targets, advances, fallbacks, source references and charged DATA');

    const controls=card.locator('.srb-controls');await openDetails(controls);
    assert.match(await controls.textContent(),/eight calibration tasks.*known-positive controls, not held-out success evidence/);
    assert.match(await controls.textContent(),/historical bank had already scanned the cohort/);
    assert.match(await controls.textContent(),/additional model payload is zero/);
    assert.match(await controls.textContent(),/not a codec compression ratio/);
    assert.equal(benchmark.summary.groups.training.matched,0);assert.equal(benchmark.summary.groups.calibration.matched,8);
    assert.equal(benchmark.summary.groups.calibration.tasks,8);
    const controlTables=controls.locator(':scope>.srb-scroll table');assert.equal(await controlTables.count(),4);
    for(let i=0;i<4;i++){
      const group=i<2?'training':'calibration',name=contexts[i%2],record=benchmark[group].find(item=>item.context===name);
      const displayed=await rows(controlTables.nth(i));assert.equal(displayed.length,1);
      assert.deepEqual(displayed[0].map(numeric),[record.task_count,record.literal.complete_logical_bytes,record.bank.complete_logical_bytes,record.savings_bytes]);
      assert.equal(record.encoded_targets,0,'greedy calibration encoding must not be presented as an advance payload');
    }
    checks.push('training, eight known-positive controls and stronger lookup baseline remain separate from held-out benefit');

    await page.fill('#sh-source','A000035');await page.fill('#sh-target','A000290');await page.selectOption('#sbc01-mode','full');
    await page.locator('#sh-pair-form button').first().click();
    await page.waitForFunction(()=>document.querySelector('#sh-pair-result').textContent.startsWith('A000035 → A000290:'));
    const before=await page.evaluate(()=>document.querySelector('[data-library]').sequenceWorkspace.snapshot());
    for(const details of [card,card.locator('.srb-cost-details').first(),controls]){
      await details.locator(':scope>summary').focus();await page.keyboard.press('Enter');await page.keyboard.press('Enter');
    }
    const after=await page.evaluate(()=>document.querySelector('[data-library]').sequenceWorkspace.snapshot());
    assert.deepEqual(after,before);
    assert.equal(await page.inputValue('#sh-source'),'A000035');assert.equal(await page.inputValue('#sh-target'),'A000290');
    assert.equal(await page.inputValue('#sbc01-mode'),'full');assert.equal(await page.inputValue('#uws-grammar'),'full');
    checks.push('report disclosure toggles leave the selected pair, constructor family and workspace snapshot unchanged');

    for(const width of [1280,390,320]){
      await page.setViewportSize({width,height:1000});await settled(page);
      await card.evaluate(element=>element.scrollIntoView({block:'start'}));await settled(page);
      assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1),true,'page overflow at '+width);
      await page.screenshot({path:path.join(out,'reuse-'+width+'.png')});report.widths.push(width);checks.push('responsive benchmark and expanded cost tables '+width);
    }
    const region=card.locator('[data-srb-context=standalone]> .srb-scroll');
    assert.equal(await region.getAttribute('tabindex'),'0');
    await region.evaluate(element=>{element.scrollLeft=0;element.scrollIntoView({block:'center'});});await region.focus();
    let dimensions=await region.evaluate(element=>({left:element.scrollLeft,max:element.scrollWidth-element.clientWidth}));assert.ok(dimensions.max>0);
    for(let i=0;i<60&&dimensions.left<dimensions.max-2;i++){
      await page.keyboard.press('ArrowRight');await page.evaluate(()=>new Promise(resolve=>requestAnimationFrame(()=>requestAnimationFrame(resolve))));
      dimensions=await region.evaluate(element=>({left:element.scrollLeft,max:element.scrollWidth-element.clientWidth}));
    }
    assert.ok(dimensions.left>=dimensions.max-2,'keyboard did not reach rightmost benchmark column');
    assert.equal(await region.evaluate(element=>document.activeElement===element),true);
    const lastHeader=await region.locator('thead th').last().evaluate(element=>({text:element.textContent,right:element.getBoundingClientRect().right})),bounds=await region.boundingBox();
    assert.match(lastHeader.text,/Savings bytes/);assert.ok(lastHeader.right<=bounds.x+bounds.width+2);
    await page.screenshot({path:path.join(out,'reuse-keyboard-final-320.png')});checks.push('keyboard focuses the table and reaches its rightmost cost column at 320px');

    assert.deepEqual(constructorRequests,[]);
    assert.equal(await page.locator('#sbc01-constructor').getAttribute('data-status'),'idle');
    checks.push('opening the report, checking costs and reading disclosures starts no constructor worker');

    const plainContext=await browser.newContext({javaScriptEnabled:false,viewport:{width:320,height:1000}}),plain=await plainContext.newPage();observe(plain);
    await plain.goto(new URL('sequence-library.html',base).href);
    await plain.locator('#uws-calculate-connection>summary').focus();await plain.keyboard.press('Enter');assert.equal(await plain.locator('#uws-calculate-connection').evaluate(e=>e.open),true);
    const nativeCard=plain.locator('#srb01-benchmark');assert.equal(await nativeCard.evaluate(element=>element.open),false);
    await nativeCard.locator(':scope>summary').focus();await plain.keyboard.press('Enter');assert.equal(await nativeCard.evaluate(element=>element.open),true);
    assert.equal(await nativeCard.locator('.srb-context').count(),2);
    assert.equal(await nativeCard.getByRole('link',{name:'Download SRB-01',exact:true}).count(),1);
    const noJS=await nativeJSON(plain,nativeCard.getByRole('link',{name:'Complete benchmark results (JSON)',exact:true}),'benchmark-nojs.json',metadata);
    assert.deepEqual(noJS,benchmark);
    assert.equal(await plain.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1),true);
    await plain.screenshot({path:path.join(out,'reuse-nojs-320.png')});
    const proof=nativeCard.getByRole('link',{name:'Codec proofs, scope and replay commands',exact:true});await proof.focus();await plain.keyboard.press('Enter');
    await plain.waitForURL('**/sequence-reuse/proofs.html');assert.match(await plain.locator('h1').textContent(),/Eight signed advances: measured reuse costs/);
    assert.equal(await plain.getByRole('link',{name:'Complete measured results (JSON)',exact:true}).count(),1);
    await plainContext.close();checks.push('no-JavaScript native disclosure, result download and keyboard proof navigation remain available');

    assert.deepEqual(errors,[]);report.status='PASS';writeReport();
    console.log(JSON.stringify({status:'PASS',base_url:base,output:out,checks:checks.length,report:path.join(out,'report.json')}));
  }catch(error){
    report.status='FAIL';report.failure={message:error.message,stack:error.stack,url:page&&!page.isClosed()?page.url():null};
    if(page&&!page.isClosed())try{await page.screenshot({path:path.join(out,'failure.png')});}catch{}
    writeReport();throw error;
  }finally{await browser?.close();}
})().catch(error=>{console.error(error);process.exitCode=1;});
