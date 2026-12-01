const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const source = fs.readFileSync(path.join(__dirname, '../website/assets/glossary.js'), 'utf8');

function lookupPage(search = '', extra = []) {
  const events = {};
  const timers = new Map();
  let nextTimer = 0;
  const document = {activeElement: null, querySelector: key => nodes[key]};
  function node(id, extra = {}) {
    return {id, hidden: true, value: '', ...extra,
      addEventListener(event, callback) { events[id+':'+event] = callback; },
      focus() { document.activeElement = this; }, scrollIntoView() { this.scrolled = true; }};
  }
  const entries = [
    node('cokernel', {dataset: {term: 'Cokernel', search: 'Cokernel Quotient by the image of a linear map. Contrast nullspace.', subject: 'linear'}}),
    node('kernel', {dataset: {term: 'Kernel', aliases: 'Nullspace\nNull space', search: 'Kernel Nullspace Null space Vectors sent to zero by a linear map.', subject: 'linear'}}),
    node('kernel-pair', {dataset: {term: 'Kernel pair', search: 'Kernel pair Two inputs with the same image.', subject: 'linear'}}),
    node('nullspace-notes', {dataset: {term: 'Nullspace notes', search: 'Nullspace notes A longer term beginning with the alias.', subject: 'linear'}}),
    node('seed-rank', {dataset: {term: 'Seed rank', search: 'Seed rank Least generating family.', subject: 'operators'}}),
    node('ulp', {dataset: {term: 'ULP', search: 'ULP Spacing at precision 3 in R².', subject: 'arithmetic'}}),
    ...extra.map(item => node(item.id, {dataset: item}))
  ];
  const list = node('glossary-results', {children: entries.slice(), append(child) {
    this.children.splice(this.children.indexOf(child), 1); this.children.push(child);
  }});
  const nodes = {};
  for (const id of ['glossary-lookup','glossary-form','glossary-query','glossary-subject','glossary-status','glossary-matches',
    'glossary-results-title','glossary-result-pages','glossary-result-previous','glossary-result-next','glossary-result-page']) nodes['#'+id] = node(id);
  nodes['#glossary-results'] = list;
  nodes['#glossary-subject'].options = ['', 'linear', 'operators', 'arithmetic'].map(value => ({value}));
  const location = new URL('https://example.test/collection/GLOSSARY.html'+search+'#power-series');
  const history = {
    replaceState(a, b, url) { location.href = String(url); },
    pushState(a, b, url) { location.href = String(url); }
  };
  vm.runInNewContext(source, {document, location, history, URL,
    window: {addEventListener(name, callback) { events[name] = callback; }},
    setTimeout(callback) { timers.set(++nextTimer, callback); return nextTimer; },
    clearTimeout(id) { timers.delete(id); }});
  return {nodes, document, location, entries,
    backOrForward() { events.popstate(); },
    event(id, event) { events[id+':'+event]({preventDefault() {}}); },
    search(text) { nodes['#glossary-query'].value = text; this.event('glossary-query','input'); },
    flush() { for (const fn of timers.values()) fn(); timers.clear(); },
    visible() { return list.children.filter(entry => !entry.hidden).map(entry => entry.id); }};
}

let p = lookupPage();
assert.equal(p.nodes['#glossary-form'].hidden, false);
assert.equal(p.nodes['#glossary-matches'].hidden, true);
assert.equal(p.document.activeElement, null, 'Opening lookup does not steal focus from a direct definition');
p.document.activeElement = p.nodes['#glossary-query'];
p.search('kernel');
assert.deepEqual(p.visible(), ['kernel', 'kernel-pair', 'cokernel'], 'Exact names and prefixes precede definition matches');
assert.equal(p.document.activeElement, p.nodes['#glossary-query'], 'Typing preserves input focus');
p.flush();
assert.equal(p.nodes['#glossary-status'].textContent, '3 matching terms.');
assert.equal(p.location.searchParams.get('q'), 'kernel');
assert.equal(p.location.hash, '#power-series', 'Lookup preserves a definition anchor');
p.event('glossary-form','submit');
assert.equal(p.document.activeElement, p.nodes['#glossary-results-title']);

p.search('sent zero');
assert.deepEqual(p.visible(), ['kernel'], 'Readers can search using words from a definition');
p.nodes['#glossary-subject'].value = 'operators';
p.event('glossary-subject','change');
assert.deepEqual(p.visible(), [], 'The subject and word filters combine');
assert.match(p.nodes['#glossary-status'].textContent, /No matching terms/);
p.search('');
assert.deepEqual(p.visible(), ['seed-rank'], 'Selecting a subject alone lists its entries');
p.event('glossary-form','reset');
assert.equal(p.nodes['#glossary-subject'].value, '');
assert.equal(p.nodes['#glossary-matches'].hidden, true);
assert.equal(p.document.activeElement, p.nodes['#glossary-query']);
assert.equal(p.location.search, '');

for (const query of ['SEED-RANK', 'seed–rank']) {
  p.search(query);
  assert.deepEqual(p.visible(), ['seed-rank']);
}
for (const query of ['NULLSPACE', 'nullspace', '  null space  ', 'null-space']) {
  p.search(query);
  assert.equal(p.visible()[0], 'kernel', 'An exact alias precedes name prefixes and incidental definition matches');
}
p.nodes['#glossary-subject'].value = 'operators';
p.event('glossary-subject','change');
assert.deepEqual(p.visible(), [], 'Alias matches still respect the subject filter');
p.event('glossary-form','reset');
p.search(' – ');
assert.equal(p.nodes['#glossary-matches'].hidden, true, 'A normalized blank query does not show every entry');
p.search('r2');
assert.deepEqual(p.visible(), ['ulp'], 'Compatibility characters match ordinary keyboard spellings');
p.search('kernel');
p.search('zzzz');
p.flush();
assert.match(p.nodes['#glossary-status'].textContent, /No matching terms/, 'Only the latest delayed count is announced');

p = lookupPage('?q=kernel&subject=linear');
assert.deepEqual(p.visible(), ['kernel', 'kernel-pair', 'cokernel'], 'Shared lookup addresses restore query and subject');
assert.equal(p.document.activeElement, null);
p.location.search = '?q=least&subject=operators';
p.backOrForward();
assert.equal(p.nodes['#glossary-query'].value, 'least');
assert.deepEqual(p.visible(), ['seed-rank'], 'Back and Forward restore the lookup described by the address');
assert.equal(p.document.activeElement, null, 'History restores filters without stealing passage focus');
p = lookupPage('?q=nullspace&subject=linear');
assert.equal(p.visible()[0], 'kernel', 'Shared alias queries use the same ranking');
p = lookupPage('?subject=unknown&q=%3Cscript%3E');
assert.equal(p.nodes['#glossary-subject'].value, '');
assert.deepEqual(p.visible(), []);

const many = Array.from({length: 23}, (_, i) => ({
  id: 'matrix-' + i, term: 'Matrix ' + String(i).padStart(2, '0'), search: 'Matrix and linear algebra',
  subject: i < 22 ? 'linear' : 'operators'
}));
p = lookupPage('?q=matrix', many);
assert.deepEqual(p.visible(), many.slice(0, 10).map(x => x.id));
assert.equal(p.nodes['#glossary-result-previous'].disabled, true);
assert.equal(p.nodes['#glossary-status'].textContent, '23 matching terms. Showing 1–10.');
p.event('glossary-result-next', 'click');
assert.deepEqual(p.visible(), many.slice(10, 20).map(x => x.id));
assert.equal(p.location.searchParams.get('lookup_page'), '2');
assert.equal(p.location.hash, '#glossary-results-title');
assert.equal(p.document.activeElement, p.nodes['#glossary-results-title']);
p.event('glossary-result-next', 'click');
assert.deepEqual(p.visible(), many.slice(20).map(x => x.id));
assert.equal(p.nodes['#glossary-result-next'].disabled, true);
assert.equal(p.nodes['#glossary-result-page'].textContent, 'Page 3 of 3');
p.location.search = '?q=matrix&lookup_page=2';
p.backOrForward();
assert.deepEqual(p.visible(), many.slice(10, 20).map(x => x.id));
p.nodes['#glossary-subject'].value = 'operators';
p.event('glossary-subject','change');
assert.deepEqual(p.visible(), ['matrix-22']);
assert.equal(p.location.searchParams.has('lookup_page'), false);
assert.equal(p.nodes['#glossary-result-pages'].hidden, true);
p = lookupPage('?q=matrix&lookup_page=400', many);
assert.deepEqual(p.visible(), many.slice(20).map(x => x.id));
assert.equal(p.location.searchParams.get('lookup_page'), '3');
p = lookupPage('?q=linear+algebra', [
  {id: 'scattered', term: 'A scattered match', search: 'Linear maps used in algebra', subject: 'linear'},
  {id: 'phrase', term: 'A phrase match', search: 'Consider linear algebra', subject: 'linear'},
  {id: 'name', term: 'Introductory linear algebra', search: 'Introductory linear algebra', subject: 'linear'}
]);
assert.deepEqual(p.visible(), ['name', 'phrase', 'scattered'], 'Name words and contiguous phrases precede scattered matches');
console.log('PASS: glossary ranking, paging, subjects, keyboard focus, shared addresses and announcements');
