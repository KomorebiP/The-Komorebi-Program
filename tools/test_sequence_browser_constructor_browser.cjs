/* Selected-pair construction and failure lifecycle acceptance. Komorebi P. */
const {chromium}=require('playwright');
const assert=require('node:assert/strict');
const fs=require('node:fs');
const path=require('node:path');
const crypto=require('node:crypto');

const base=process.argv[2]||'http://127.0.0.1:8859/';
const out=path.resolve(process.argv[3]||'browser-constructor-browser');
const workerPattern='**/sequence-constructor-worker.mjs*';
const checks=[],errors=[],downloads=[];
const report={status:'running',base_url:base,command:process.argv.slice(0),checks,pageErrors:errors,downloads};
fs.mkdirSync(out,{recursive:true});
const writeReport=()=>fs.writeFileSync(path.join(out,'report.json'),JSON.stringify(report,null,2)+'\n');
const label=n=>'A'+String(n).padStart(6,'0');

async function settled(page){
  await page.evaluate(async()=>{
    await window.MathJax?.startup?.promise;
    await window.KomorebiMath?.ready;
    await document.fonts.ready;
    await new Promise(resolve=>requestAnimationFrame(()=>requestAnimationFrame(resolve)));
  });
}
async function ready(page){
  await page.locator('#sbc01-constructor[data-ready=true]').waitFor({timeout:90000});
  await page.locator('#sbc01-form').waitFor({state:'visible'});
  assert.equal(await page.locator('[data-uws-panel=connections]').isVisible(),true);
}
async function terminal(page,expected,timeout=30000){
  await page.waitForFunction(()=>{
    const status=document.querySelector('#sbc01-constructor')?.dataset.status;
    return ['constructed','verified','rejected','unavailable','cancelled'].includes(status);
  },null,{timeout});
  const actual=await page.locator('#sbc01-constructor').getAttribute('data-status');
  assert.equal(actual,expected,await page.locator('#sbc01-status').textContent());
  assert.equal(await page.locator('#sbc01-constructor').getAttribute('aria-busy'),'false');
  assert.equal(await page.locator('#sbc01-cancel').isDisabled(),true);
}
async function pair(page,source,target,mode){
  await page.fill('#sh-source',label(source));
  await page.fill('#sh-target',label(target));
  await page.selectOption('#sbc01-mode',mode);
  await page.locator('#sh-pair-form button').first().click();
  const prefix=label(source)+' → '+label(target)+':';
  await page.waitForFunction(value=>document.querySelector('#sh-pair-result').textContent.startsWith(value),prefix);
  assert.equal(await page.inputValue('#uws-grammar'),mode);
  assert.equal(await page.inputValue('#sbc01-mode'),mode);
}
async function construct(page,expected='constructed',keyboard=false){
  if(keyboard){await page.locator('#sbc01-build').focus();await page.keyboard.press('Enter');}
  else await page.click('#sbc01-build');
  await terminal(page,expected);
}
async function certificate(page,name){
  const link=page.locator('#sbc01-export');
  await link.waitFor({state:'visible'});
  const [download]=await Promise.all([page.waitForEvent('download'),link.click()]);
  const filename=path.join(out,name);await download.saveAs(filename);
  const raw=fs.readFileSync(filename),value=JSON.parse(raw.toString('utf8'));
  assert.equal(value.schema,'SBC01-operator-v1');
  const costs=value.description_bytes;
  assert.equal(costs.source+costs.target+costs.operator+costs.boundary+costs.other_payload,costs.full_payload);
  downloads.push({file:name,bytes:raw.length,sha256:crypto.createHash('sha256').update(raw).digest('hex'),mode:value.mode,source:value.source.archive_id,target:value.target.archive_id});
  return {value,filename};
}
async function selectionLink(page){
  await page.evaluate(()=>Object.defineProperty(navigator,'clipboard',{configurable:true,value:{writeText:async()=>{throw Error('clipboard denied for acceptance');}}}));
  const options=page.locator('.uws-workspace-options');if(!await options.evaluate(el=>el.open))await options.locator(':scope>summary').click();
  await page.click('#uws-share');await page.locator('#uws-link-wrap').waitFor({state:'visible'});
  const href=await page.inputValue('#uws-link'),url=new URL(href);
  assert.equal(url.search,'');assert.match(url.hash,/^#workspace\?/);
  return {href,state:JSON.parse(new URLSearchParams(url.hash.split('?').slice(1).join('?')).get('workspace'))};
}
async function checkFit(page,width){
  await page.setViewportSize({width,height:1000});await settled(page);
  assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1),true,'horizontal page overflow at '+width);
}
function listen(page){page.on('pageerror',error=>errors.push({url:page.url(),message:error.message}));}

// Test observation uses real native workers. Only the constructor worker URL is
// replaced in the two dedicated failure contexts; all index/model workers stay real.
async function fakeWorkerPage(browser,body){
  const context=await browser.newContext({viewport:{width:1280,height:1000},reducedMotion:'reduce'});
  await context.addInitScript(()=>{
    const NativeWorker=window.Worker;
    window.__sbcTestWorkers=[];window.__sbcTestMessages=[];window.__sbcTestPollers=[];
    const nativeInterval=window.setInterval.bind(window);
    window.setInterval=(callback,delay,...args)=>{
      const timer=nativeInterval(callback,delay,...args);
      if(delay===500)window.__sbcTestPollers.push(timer);
      return timer;
    };
    window.Worker=class extends NativeWorker{
      constructor(url,options){
        super(url,options);
        if(/\/sequence-constructor-worker\.mjs(?:\?|$)/.test(String(url))){
          window.__sbcTestWorkers.push(this);
          this.addEventListener('message',({data})=>window.__sbcTestMessages.push({id:data.id,error:data.error||null}));
        }
      }
    };
  });
  const page=await context.newPage();listen(page);
  await page.route(workerPattern,route=>route.fulfill({status:200,contentType:'text/javascript',body}));
  await page.goto(new URL('sequence-library.html#sbc01-constructor',base).href);await ready(page);
  return {context,page};
}

(async()=>{
  let browser,page;
  try{
    browser=await chromium.launch({headless:true,...(process.platform==='win32'?{channel:'msedge'}:{})});
    const context=await browser.newContext({viewport:{width:1280,height:1000},reducedMotion:'reduce'});
    page=await context.newPage();listen(page);
    await page.goto(new URL('sequence-library.html#sbc01-constructor',base).href);await ready(page);
    assert.equal(await page.locator('#sbc01-constructor').getAttribute('data-status'),'idle');
    assert.equal(await page.locator('#sbc01-export').isVisible(),false);

    await pair(page,35,4766,'full');await construct(page,'constructed',true);
    assert.match(await page.locator('#sbc01-result').textContent(),/source-only identities hold at every local index/);
    assert.equal(await page.locator('#sbc01-result [data-math-plain],#sbc01-result .sbc01-word-0').count()>0,true);
    const full=await certificate(page,'full-A000035-A004766.json');
    assert.equal(full.value.mode,'full');assert.equal(full.value.source.archive_id,35);assert.equal(full.value.target.archive_id,4766);assert.equal(full.value.operators.length,4);
    checks.push('keyboard constructs actual full 35→4766 and exports a checked four-lane certificate');

    await pair(page,79,45,'causal');await construct(page);
    assert.match(await page.locator('#sbc01-result').textContent(),/regular rational multiplier/);
    const causal=await certificate(page,'causal-A000079-A000045.json');
    assert.equal(causal.value.mode,'causal');assert.ok(causal.value.causal.numerator.length);assert.ok(causal.value.causal.denominator.length);
    checks.push('actual causal 79→45 constructs and exports the rational multiplier');

    const forged=structuredClone(full.value);forged.target.offset+=1;
    await page.locator('#sbc01-import').setInputFiles({name:'forged-offset.json',mimeType:'application/json',buffer:Buffer.from(JSON.stringify(forged))});
    await terminal(page,'rejected');
    assert.match(await page.locator('#sbc01-status').textContent(),/offset|binding|model/i);
    assert.equal(await page.inputValue('#sh-source'),'A000079');assert.equal(await page.inputValue('#sh-target'),'A000045');
    assert.equal(await page.inputValue('#sbc01-mode'),'causal');assert.equal(await page.inputValue('#uws-grammar'),'causal');
    assert.equal(await page.locator('#sbc01-export').isVisible(),false);
    checks.push('forged archived offset is rejected before changing the selected pair or family');

    await page.locator('#sbc01-import').setInputFiles(full.filename);await terminal(page,'verified');
    assert.equal(await page.inputValue('#sh-source'),'A000035');assert.equal(await page.inputValue('#sh-target'),'A004766');
    assert.equal(await page.inputValue('#sbc01-mode'),'full');assert.equal(await page.inputValue('#uws-grammar'),'full');
    assert.equal(await page.locator('#sbc01-export').isVisible(),true);
    checks.push('valid certificate import checks raw bindings then restores its pair and constructor family');

    // These two regressions deliberately keep the same constructor family.
    // Neither SBC action may rely on a scope change to synchronize UWS state.
    const fixtureURL=new URL('sequence-constructor/certificates/A000035-A000290-full.json',base).href;
    const fixtureResponse=await context.request.get(fixtureURL);assert.equal(fixtureResponse.ok(),true,'second checked full certificate unavailable');
    const fixtureRaw=await fixtureResponse.body(),otherFull=JSON.parse(fixtureRaw.toString('utf8'));
    assert.equal(otherFull.schema,'SBC01-operator-v1');assert.equal(otherFull.mode,'full');assert.equal(otherFull.source.archive_id,35);assert.equal(otherFull.target.archive_id,290);
    const fixturePath=path.join(out,'checked-full-A000035-A000290.json');fs.writeFileSync(fixturePath,fixtureRaw);
    downloads.push({file:path.basename(fixturePath),bytes:fixtureRaw.length,sha256:crypto.createHash('sha256').update(fixtureRaw).digest('hex'),mode:otherFull.mode,source:35,target:290,via:'static checked fixture',url:fixtureURL});
    const integrationFailures=[];report.integrationCases=[];
    async function recordIntegration(name,a,b,requireClassification){
      if(requireClassification)await page.waitForFunction(prefix=>document.querySelector('#sh-pair-result').textContent.startsWith(prefix),label(a)+' → '+label(b)+':',{timeout:5000}).catch(()=>{});
      const snapshot=await page.evaluate(()=>document.querySelector('[data-library]').sequenceWorkspace.snapshot());
      const linked=await selectionLink(page),classification=await page.locator('#sh-pair-result').textContent();
      const failures=[];
      for(const [channel,value]of [['snapshot',snapshot],['shared fragment',linked.state]]){
        if(value.source?.id!==label(a)||value.target?.id!==label(b)||value.grammar!=='full')failures.push(channel+' retained '+JSON.stringify({source:value.source?.id,target:value.target?.id,grammar:value.grammar}));
      }
      if(requireClassification&&!classification.startsWith(label(a)+' → '+label(b)+':'))failures.push('classification retained '+classification);
      report.integrationCases.push({name,status:failures.length?'FAIL':'PASS',dom:{source:await page.inputValue('#sh-source'),target:await page.inputValue('#sh-target'),family:await page.inputValue('#sbc01-mode')},snapshot:{source:snapshot.source?.id,target:snapshot.target?.id,grammar:snapshot.grammar},shared:{source:linked.state.source?.id,target:linked.state.target?.id,grammar:linked.state.grammar},classification,failures});
      if(failures.length)integrationFailures.push({name,failures});else checks.push(name);
    }
    await page.fill('#sh-source','A000079');await page.fill('#sh-target','A000045');
    assert.equal(await page.inputValue('#sbc01-mode'),'full');assert.equal(await page.inputValue('#uws-grammar'),'full');
    // No Check connection submission or family-selection event occurs here.
    await construct(page,'unavailable');
    await recordIntegration('same-family SBC attempt synchronizes raw pair edits into workspace snapshot and share',79,45,false);

    // Establish a different, coherent UWS pair first, then import without a
    // family change. Accepted import must refresh both state and classification.
    await pair(page,79,45,'full');
    await page.locator('#sbc01-import').setInputFiles(fixturePath);await terminal(page,'verified');
    assert.equal(await page.inputValue('#sh-source'),'A000035');assert.equal(await page.inputValue('#sh-target'),'A000290');
    await recordIntegration('same-family full import synchronizes workspace snapshot share and classification',35,290,true);
    assert.deepEqual(integrationFailures,[],'SBC selected-pair integration must not depend on a scope change');

    await pair(page,35,338,'tail');await construct(page);
    assert.match(await page.locator('#sbc01-result').textContent(),/finite DATA term vanishes/);
    assert.match(await page.locator('#sbc01-result').textContent(),/exact local cutoff/);
    const tail=await certificate(page,'tail-A000035-A000338.json');
    assert.equal(tail.value.mode,'tail');assert.equal(tail.value.residuals.length,4);
    assert.ok(tail.value.residuals.some(poly=>poly.some(c=>c!=='0')));
    assert.ok(tail.value.boundary.lane_cutoff>0);
    assert.equal(tail.value.boundary.safe_local_cutoff,4*tail.value.boundary.lane_cutoff);
    checks.push('actual tail 35→338 retains nonzero DATA, cutoffs and disjoint complete costs');

    await pair(page,4,7,'full');await construct(page,'unavailable');
    assert.equal(await page.locator('#sbc01-export').isVisible(),false);assert.equal(await page.locator('#sbc01-result').textContent(),'');
    assert.match(await page.locator('#sbc01-constructor').textContent(),/unavailable even when|not a general impossibility/i);
    checks.push('full 4→7 is unavailable without retaining an earlier certificate');

    // Restore a populated tail result to test formula and certificate layout.
    await page.locator('#sbc01-import').setInputFiles(tail.filename);await terminal(page,'verified');
    const {href:shared,state:saved}=await selectionLink(page);
    assert.equal(saved.source.id,'A000035');assert.equal(saved.target.id,'A000338');assert.equal(saved.grammar,'tail');
    const restored=await context.newPage();listen(restored);let autoWorkers=0;
    restored.on('request',request=>{if(/\/sequence-constructor-worker\.mjs(?:\?|$)/.test(request.url()))autoWorkers++;});
    await restored.goto(shared);await ready(restored);await settled(restored);
    assert.equal(await restored.inputValue('#sh-source'),'A000035');assert.equal(await restored.inputValue('#sh-target'),'A000338');
    assert.equal(await restored.inputValue('#sbc01-mode'),'tail');assert.equal(await restored.inputValue('#uws-grammar'),'tail');
    assert.equal(await restored.locator('#sbc01-constructor').getAttribute('data-status'),'idle');
    assert.equal(await restored.locator('#sbc01-export').isVisible(),false);assert.equal(autoWorkers,0);
    await restored.close();checks.push('fragment link restores pair and family without automatically constructing');

    for(const width of [1280,390,320]){
      await checkFit(page,width);await page.locator('#sbc01-constructor').evaluate(el=>el.scrollIntoView({block:'start'}));await settled(page);
      await page.screenshot({path:path.join(out,'constructor-'+width+'.png')});checks.push('responsive constructed-tail view '+width);
    }

    const accounting=page.locator('#sut01-accounting>details').first();
    if(!await accounting.evaluate(el=>el.open))await accounting.locator(':scope>summary').click();
    const region=accounting.locator('.sov-scroll');await region.evaluate(el=>{el.scrollLeft=0;el.scrollIntoView({block:'center'});});
    await region.focus();assert.equal(await region.evaluate(el=>document.activeElement===el),true);
    let metrics=await region.evaluate(el=>({left:el.scrollLeft,max:el.scrollWidth-el.clientWidth}));assert.ok(metrics.max>0,'320px accounting table should exercise horizontal scrolling');
    for(let n=0;n<50&&metrics.left<metrics.max-2;n++){
      await page.keyboard.press('ArrowRight');await page.evaluate(()=>new Promise(resolve=>requestAnimationFrame(()=>requestAnimationFrame(resolve))));
      metrics=await region.evaluate(el=>({left:el.scrollLeft,max:el.scrollWidth-el.clientWidth}));
    }
    assert.ok(metrics.left>=metrics.max-2,'keyboard did not reach final accounting column');
    const finalHeader=await region.locator('thead th').last().evaluate(el=>({text:el.textContent,right:el.getBoundingClientRect().right}));
    assert.match(finalHeader.text,/Typed endpoint union/);assert.ok(finalHeader.right<=(await region.boundingBox()).x+(await region.boundingBox()).width+2);
    assert.equal(await region.evaluate(el=>document.activeElement===el),true);
    await page.screenshot({path:path.join(out,'accounting-keyboard-final-320.png')});checks.push('keyboard reaches the final accounting column in the native horizontal scroll region');

    const noJS=await browser.newContext({javaScriptEnabled:false,viewport:{width:320,height:1000}}),plain=await noJS.newPage();
    await plain.goto(new URL('sequence-library.html#sbc01-constructor',base).href);
    assert.equal(await plain.locator('#sbc01-form').isVisible(),false);assert.equal(await plain.locator('#sbc01-js-note').isVisible(),true);
    const bounds=plain.locator('#sbc01-constructor>details');await bounds.locator(':scope>summary').focus();await plain.keyboard.press('Enter');
    assert.equal(await bounds.evaluate(el=>el.open),true);assert.match(await bounds.textContent(),/degree at most 16|degree.*16/);
    assert.equal(await plain.getByRole('link',{name:'Download SBC-01',exact:true}).count(),1);
    assert.equal(await plain.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1),true);
    await plain.screenshot({path:path.join(out,'constructor-nojs-320.png')});await noJS.close();
    checks.push('no-JavaScript bounds, portable downloads and native keyboard disclosure remain usable');

    const stalled=await fakeWorkerPage(browser,'self.onmessage=()=>{};');
    await pair(stalled.page,35,4766,'full');await stalled.page.click('#sbc01-build');
    await stalled.page.waitForFunction(()=>window.__sbcTestWorkers.length===1&&document.querySelector('#sbc01-constructor').dataset.status==='working');
    await stalled.page.locator('#sbc01-cancel').focus();await stalled.page.keyboard.press('Enter');await terminal(stalled.page,'cancelled');
    assert.equal(await stalled.page.locator('#sbc01-export').isVisible(),false);assert.equal(await stalled.page.locator('#sbc01-result').textContent(),'');
    checks.push('keyboard cancellation terminates an in-flight constructor without accepting a result');

    await stalled.page.click('#sbc01-build');
    await stalled.page.waitForFunction(()=>window.__sbcTestWorkers.length===2&&document.querySelector('#sbc01-constructor').dataset.status==='working');
    await stalled.page.fill('#sh-target','A000045');await terminal(stalled.page,'cancelled');
    assert.equal(await stalled.page.locator('#sbc01-export').isVisible(),false);checks.push('pair edits invalidate an in-flight construction');

    await pair(stalled.page,35,4766,'full');const watchStarted=Date.now();await stalled.page.click('#sbc01-build');
    await terminal(stalled.page,'unavailable',30000);assert.match(await stalled.page.locator('#sbc01-status').textContent(),/Time limit reached.*not a mathematical exclusion/);
    assert.equal(await stalled.page.locator('#sbc01-export').isVisible(),false);report.watchdog_elapsed_ms=Date.now()-watchStarted;
    await stalled.context.close();checks.push('20-second watchdog terminates a stalled worker as unavailable');

    const wrongTicket=await fakeWorkerPage(browser,`
      let job;
      self.onmessage=({data})=>{
        if(data.kind==='release-current'){
          self.postMessage({id:job.id,error:'SBC_TEST_CURRENT_REPLY'});return;
        }
        job=data;
        self.postMessage({id:job.id-1,result:{status:'constructed',verification:{valid:true},certificate:{schema:'intentionally-invalid-stale-payload'}}});
      };
    `);
    await pair(wrongTicket.page,35,4766,'full');await wrongTicket.page.click('#sbc01-build');
    await wrongTicket.page.waitForFunction(()=>window.__sbcTestMessages.length===1);
    assert.equal(await wrongTicket.page.locator('#sbc01-constructor').getAttribute('data-status'),'working');
    assert.equal(await wrongTicket.page.locator('#sbc01-export').isVisible(),false);assert.equal(await wrongTicket.page.locator('#sbc01-result').textContent(),'');
    await wrongTicket.page.evaluate(()=>window.__sbcTestWorkers.at(-1).postMessage({kind:'release-current'}));
    await terminal(wrongTicket.page,'unavailable');assert.equal(await wrongTicket.page.locator('#sbc01-status').textContent(),'SBC_TEST_CURRENT_REPLY');
    await wrongTicket.context.close();checks.push('mismatched worker ticket is ignored until the current-ticket reply arrives');

    const stalePair=await fakeWorkerPage(browser,`
      let job;
      const certificate=${JSON.stringify(full.value)};
      self.onmessage=({data})=>{
        if(data.kind==='release-old-result'){
          self.postMessage({id:job.id,result:{status:'constructed',certificate,verification:{valid:true,exactIdentities:4,rawBoundaryChecks:0,bindingsChecked:true}}});return;
        }
        job=data;
        self.postMessage({id:job.id-1,error:'SBC_TEST_OLD_RESULT_READY'});
      };
    `);
    await pair(stalePair.page,35,4766,'full');await stalePair.page.click('#sbc01-build');
    await stalePair.page.waitForFunction(()=>window.__sbcTestMessages.some(message=>message.error==='SBC_TEST_OLD_RESULT_READY'));
    assert.equal(await stalePair.page.locator('#sbc01-constructor').getAttribute('data-status'),'working');
    const pollers=await stalePair.page.evaluate(()=>{
      const count=window.__sbcTestPollers.length;
      // Hold only this fake context's periodic key poller. Input listeners and
      // the production watchdog remain intact; no input event is dispatched.
      window.__sbcTestPollers.forEach(clearInterval);
      document.querySelector('#sh-source').value='A000079';
      window.__sbcTestWorkers.at(-1).postMessage({kind:'release-old-result'});
      return count;
    });
    assert.ok(pollers>0,'constructor key poller was not observed');
    await stalePair.page.waitForFunction(()=>window.__sbcTestMessages.some(message=>message.error===null));
    await terminal(stalePair.page,'cancelled');
    assert.equal(await stalePair.page.inputValue('#sh-source'),'A000079');assert.equal(await stalePair.page.inputValue('#sh-target'),'A004766');
    assert.equal(await stalePair.page.locator('#sbc01-export').isVisible(),false);assert.equal(await stalePair.page.locator('#sbc01-result').textContent(),'');
    await stalePair.context.close();checks.push('correct-ticket old result is discarded after a silent source change, independently of the 500ms fallback poller');

    assert.deepEqual(errors,[]);report.status='PASS';writeReport();
    console.log(JSON.stringify({status:'PASS',base_url:base,output:out,checks:checks.length,report:path.join(out,'report.json')}));
  }catch(error){
    report.status='FAIL';report.failure={message:error.message,stack:error.stack,url:page&&!page.isClosed()?page.url():null};
    if(page&&!page.isClosed())try{await page.screenshot({path:path.join(out,'failure.png'),fullPage:false});}catch{}
    writeReport();throw error;
  }finally{await browser?.close();}
})().catch(error=>{console.error(error);process.exitCode=1;});
