const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const {test} = require('node:test');
const source = fs.readFileSync(path.join(__dirname, '../website/assets/glossary.js'), 'utf8');

function page(address = '', saved = 'long', storageAvailable = true, lastTerm = '') {
  const ids = {}, events = {}, storage = new Map([['glossary-view', saved]]);
  if (lastTerm) storage.set('glossary-last-term', lastTerm);
  const document = {activeElement: null,
    querySelector: selector => ids[selector.slice(1)] || null,
    getElementById: id => ids[id] || null,
    createElement: tag => node('', {tagName: tag.toUpperCase()}),
    addEventListener: (name, callback) => { events['document:' + name] = callback; }};
  function node(id, extra = {}) {
    const listeners = {}, attributes = {};
    const item = {id, dataset: {}, hidden: false, tagName: 'DIV', parentElement: null,
      value: '', textContent: '', rect: {top: 1000, bottom: 1200}, ...extra,
      setAttribute: (key, value) => { attributes[key] = value; },
      getAttribute: key => attributes[key], hasAttribute: key => key in attributes,
      addEventListener: (key, callback) => { listeners[key] = callback; },
      emit: (key, event = {}) => listeners[key]?.(event),
      replaceChildren: (...children) => { item.children = children; },
      focus: () => { document.activeElement = item; }, scrollIntoView: () => { item.scrolled = true; },
      getBoundingClientRect: () => item.rect,
      closest(selector) {
        if (selector === '[data-glossary-panel]') return item.dataset.glossaryPanel ? item : item.parentElement?.closest(selector);
        if (selector === '[data-glossary-term]') return item.dataset.glossaryTerm ? item : item.parentElement?.closest(selector);
        if (selector === 'a[href]') return item.href ? item : null;
        return item.interactive ? item : null;
      }};
    if (id) ids[id] = item;
    return item;
  }
  const groups = [['linear', 'Linear foundations', ['scalar', 'kernel']], ['operators', 'Operators', ['seed', 'projector']]].map(([id, title, terms]) => {
    const panel = node('panel-' + id, {dataset: {glossaryPanel: id, title}});
    const heading = node('heading-' + id, {tagName: 'H2', parentElement: panel});
    node(id, {parentElement: panel});
    panel.terms = terms.map(key => {
      const term = node('term-' + key, {dataset: {glossaryTerm: key, title: key}, parentElement: panel});
      const heading = node('heading-' + key, {tagName: 'H3', parentElement: term});
      node(key, {parentElement: term});
      term.querySelector = () => heading;
      return term;
    });
    panel.querySelectorAll = () => panel.terms;
    panel.querySelector = () => heading;
    return panel;
  });
  const navs = [0, 1].map(index => {
    const previous = node('previous-' + index), next = node('next-' + index);
    const nav = node('nav-' + index);
    nav.querySelector = selector => selector.includes('previous') ? previous : next;
    return nav;
  });
  for (const id of ['glossary-controls', 'glossary-overview', 'glossary-panels', 'glossary-reading-controls',
    'glossary-section', 'glossary-term', 'glossary-term-picker', 'glossary-resume', 'glossary-resume-link',
    'glossary-position', 'glossary-search', 'glossary-view-long', 'glossary-path-links', 'glossary-path-notes',
    'glossary-view-slides', 'glossary-sections']) node(id);
  ids['glossary-panels'].querySelectorAll = () => groups;
  const browser = node('glossary-browser', {classList: {add() {}}});
  browser.querySelectorAll = () => navs;
  const guide = node('guide', {tagName: 'DETAILS'});
  node('alphabetical-index', {parentElement: guide});
  node('route-sample', {parentElement: guide});
  const pathList = node('glossary-paths', {tagName: 'DETAILS'});
  const pathCard = node('path-sample', {parentElement: pathList,
    dataset: {glossaryPath: 'sample', terms: 'kernel projector scalar', title: 'Sample path', notes: 'route-sample'}});
  pathCard.setAttribute('data-glossary-path', 'sample');
  pathList.querySelectorAll = () => [pathCard];
  const location = new URL('https://example.test/collection/GLOSSARY.html' + address);
  const history = {pushState(a, b, url) { location.href = String(url); }, replaceState(a, b, url) { location.href = String(url); }};
  let afterScroll;
  vm.runInNewContext(source, {document, location, history, URL,
    clearTimeout() { afterScroll = null; },
    setTimeout(callback) { afterScroll = callback; },
    window: {innerHeight: 800, addEventListener(name, callback) { events[name] = callback; }},
    localStorage: {getItem(key) { if (!storageAvailable) throw Error('blocked'); return storage.get(key); },
      setItem(key, value) { if (!storageAvailable) throw Error('blocked'); storage.set(key, value); }}});
  return {ids, groups, document, location, storage,
    scroll() { events.scroll(); afterScroll?.(); },
    select(section) { ids['glossary-section'].value = section; ids['glossary-section'].emit('change'); },
    jump(term) { ids['glossary-term'].value = term; ids['glossary-term'].emit('change'); },
    mode(mode) { ids['glossary-view-' + mode].emit('click'); },
    step(direction) { ids[(direction > 0 ? 'next-' : 'previous-') + '0'].emit('click'); },
    restore(url) { location.href = new URL(url, location).href; events.popstate(); },
    startPath() {
      pathCard.href = new URL('?view=slides&path=sample#kernel', location).href;
      let intercepted = false;
      events['document:click']({target: pathCard, preventDefault() { intercepted = true; }});
      assert.equal(intercepted, true);
    },
    link(hash, modifiers = {}) {
      const target = node('', {href: new URL(hash, location).href});
      events['document:click']({target, ...modifiers});
    },
    key(key, target = document.activeElement) { ids['glossary-panels'].emit('keydown', {key, target, preventDefault() {}}); },
    visible() { return groups.filter(group => !group.hidden).flatMap(group => group.terms.filter(term => !term.hidden).map(term => term.dataset.glossaryTerm)); }};
}

test('the landing page presents section choices and Long shows only its chosen subject', () => {
  const p = page();
  assert.equal(p.ids['glossary-overview'].hidden, false);
  assert.equal(p.ids['glossary-panels'].hidden, true);
  assert.equal(p.ids['glossary-controls'].hidden, false);
  assert.equal(p.ids['glossary-term-picker'].hidden, true);
  assert.deepEqual(p.visible(), []);
  p.select('linear');
  assert.deepEqual(p.visible(), ['scalar', 'kernel']);
  assert.deepEqual(p.ids['glossary-term'].children.map(option => option.textContent), ['kernel', 'scalar']);
  assert.equal(p.document.activeElement.id, 'heading-linear');
  assert.equal(p.ids['previous-0'].disabled, true);
  p.step(1);
  assert.deepEqual(p.visible(), ['seed', 'projector']);
  assert.equal(p.ids['next-0'].disabled, true);
  p.select('');
  assert.equal(p.ids['glossary-overview'].hidden, false);
  assert.equal(p.document.activeElement.id, 'glossary-sections');
});

test('slides retain one term, cross section boundaries, and return to the same entry in Long', () => {
  const p = page('?view=slides#scalar');
  assert.deepEqual(p.visible(), ['scalar']);
  p.step(1);
  assert.deepEqual(p.visible(), ['kernel']);
  assert.equal(p.document.activeElement.id, 'heading-kernel');
  assert.equal(p.location.hash, '#kernel');
  p.step(1);
  assert.deepEqual(p.visible(), ['seed']);
  assert.equal(p.ids['glossary-section'].value, 'operators');
  p.step(-1);
  assert.deepEqual(p.visible(), ['kernel']);
  p.mode('long');
  assert.deepEqual(p.visible(), ['scalar', 'kernel']);
  assert.equal(p.location.hash, '#kernel');
  p.mode('slides');
  assert.deepEqual(p.visible(), ['kernel']);
  p.jump('scalar');
  assert.deepEqual(p.visible(), ['scalar']);
  assert.equal(p.ids['previous-0'].disabled, true);
});

test('guided paths use their curated order across subjects, with bounded navigation and resume', () => {
  const p = page();
  p.startPath();
  assert.deepEqual(p.visible(), ['kernel']);
  assert.equal(p.ids['glossary-position'].textContent, 'Sample path · Step 1 of 3');
  assert.equal(p.ids['previous-0'].disabled, true);
  assert.deepEqual(p.ids['glossary-term'].children.map(option => option.value), ['kernel', 'projector', 'scalar']);
  p.step(1);
  assert.deepEqual(p.visible(), ['projector'], 'Skip to the route’s next term across sections');
  assert.equal(p.ids['glossary-section'].value, 'operators');
  assert.equal(p.location.searchParams.get('path'), 'sample');
  p.jump('scalar');
  assert.equal(p.ids['next-0'].disabled, true);
  p.step(1);
  assert.deepEqual(p.visible(), ['scalar']);
  p.link('#glossary-paths');
  assert.equal(p.ids['glossary-paths'].open, true);
  assert.equal(p.ids['glossary-resume-link'].href, '?view=slides&path=sample#scalar');
  p.restore('?view=slides&path=sample#projector');
  assert.equal(p.ids['glossary-position'].textContent, 'Sample path · Step 2 of 3');
  p.mode('long');
  assert.deepEqual(p.visible(), ['seed', 'projector']);
  assert.equal(p.location.hash, '#projector');
  assert.equal(p.location.searchParams.has('path'), false);
  p.restore('?view=slides&path=sample#seed');
  assert.equal(p.ids['glossary-path-links'].hidden, true, 'A related term outside the path opens in ordinary Slides');
});

test('direct links, cross-subject search links, routes and history reveal their targets', () => {
  const p = page('?q=lost&view=slides&section=linear#projector');
  assert.deepEqual(p.visible(), ['projector'], 'A canonical term link wins over a stale section parameter');
  assert.equal(p.ids['glossary-search'].open, false, 'A direct term opens with its explanations in view');
  p.link('#kernel');
  assert.deepEqual(p.visible(), ['kernel'], 'Capture reveals before the shared reader focuses its destination');
  assert.equal(p.ids['glossary-search'].open, false);
  assert.equal(p.location.hash, '#projector', 'Capture leaves history and the query to the normal link handler');
  p.link('#seed', {ctrlKey: true});
  assert.deepEqual(p.visible(), ['kernel'], 'Modified clicks retain native browser behavior');
  p.restore('?view=long#seed');
  assert.deepEqual(p.visible(), ['seed', 'projector']);
  p.restore('?view=slides#kernel');
  assert.deepEqual(p.visible(), ['kernel']);
  p.link('#alphabetical-index');
  assert.equal(p.ids.guide.open, true);
  assert.equal(p.ids['glossary-overview'].hidden, false);
  p.restore('?view=slides#%E0%A4%A');
  assert.equal(p.ids['glossary-overview'].hidden, false, 'Malformed anchors leave a usable section browser');
});

test('the overview can resume the last term reached in Long or Slides', () => {
  const p = page('', 'long', true, 'projector');
  assert.equal(p.ids['glossary-resume'].hidden, false);
  assert.equal(p.ids['glossary-resume-link'].href, '#projector');
  p.link('#projector');
  p.groups[1].terms[0].rect = {top: -200, bottom: 85};
  p.groups[1].terms[1].rect = {top: 85, bottom: 400};
  p.ids['glossary-controls'].rect = {top: 0, bottom: 70};
  p.scroll();
  assert.equal(p.ids['glossary-term'].value, 'projector', 'A partially covered earlier entry is not selected');
  p.mode('slides');
  assert.deepEqual(p.visible(), ['projector']);
  p.step(-1);
  p.link('#glossary-sections');
  assert.equal(p.ids['glossary-resume-link'].href, '#seed');
  assert.equal(page('', 'long', true, 'removed-term').ids['glossary-resume'].hidden, true);
});

test('view changes keep the selected passage visible without taking focus from the view button', () => {
  const p = page('?view=slides#kernel');
  const heading = p.ids['heading-kernel'];
  p.document.activeElement = p.ids['glossary-view-long'];
  p.mode('long');
  assert.equal(heading.scrolled, true, 'Expanding earlier entries must not displace the current passage');
  assert.equal(p.document.activeElement, p.ids['glossary-view-long']);
  heading.scrolled = false;
  p.document.activeElement = p.ids['glossary-view-slides'];
  p.mode('slides');
  assert.equal(heading.scrolled, true);
  assert.equal(p.location.hash, '#kernel');
  assert.equal(p.document.activeElement, p.ids['glossary-view-slides']);
});

test('mode preference is optional, visible term is preserved, and arrow keys leave controls alone', () => {
  const p = page('#linear', 'slides');
  assert.deepEqual(p.visible(), ['scalar']);
  assert.equal(p.location.searchParams.get('view'), 'slides', 'A saved view becomes part of the shareable address');
  p.mode('long');
  p.groups[0].terms[1].rect = {top: 100, bottom: 400};
  p.mode('slides');
  assert.deepEqual(p.visible(), ['kernel']);
  assert.equal(p.storage.get('glossary-view'), 'slides');
  p.key('ArrowRight', p.ids['heading-kernel']);
  assert.deepEqual(p.visible(), ['seed']);
  p.key('ArrowRight', {closest: () => ({})});
  assert.deepEqual(p.visible(), ['seed'], 'Selects, links and text fields keep their own keys');
  const noStorage = page('?view=unknown#kernel', 'slides', false);
  assert.deepEqual(noStorage.visible(), ['scalar', 'kernel']);
  noStorage.mode('slides');
  assert.deepEqual(noStorage.visible(), ['kernel']);
});
