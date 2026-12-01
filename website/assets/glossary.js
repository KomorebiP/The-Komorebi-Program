"use strict";

// Match text and compatibility spellings such as subscript digits and ligatures.
function glossaryWords(value) {
  return value.normalize("NFKC").toLocaleLowerCase("en").replace(/[-\u2010-\u2015\u2212]/g, " ").replace(/\s+/g, " ").trim();
}

function glossaryRank(entry, phrase, words) {
  if (!phrase) return 0;
  if (entry.term === phrase) return 0;
  if (entry.aliases.includes(phrase)) return 1;
  if (entry.term.startsWith(phrase)) return 2;
  if ([entry.term, ...entry.aliases].some(name => words.every(word => name.includes(word)))) return 3;
  return entry.text.includes(phrase) ? 4 : 5;
}

const glossary = document.querySelector("#glossary-lookup");
if (glossary) {
  const form = document.querySelector("#glossary-form");
  const query = document.querySelector("#glossary-query");
  const subject = document.querySelector("#glossary-subject");
  const status = document.querySelector("#glossary-status");
  const matches = document.querySelector("#glossary-matches");
  const title = document.querySelector("#glossary-results-title");
  const list = document.querySelector("#glossary-results");
  const pager = document.querySelector("#glossary-result-pages");
  const previous = document.querySelector("#glossary-result-previous");
  const next = document.querySelector("#glossary-result-next");
  const pageLabel = document.querySelector("#glossary-result-page");
  const pageSize = 10;
  const entries = Array.from(list.children, node => ({node,
    term: glossaryWords(node.dataset.term), text: glossaryWords(node.dataset.search),
    aliases: (node.dataset.aliases || '').split('\n').filter(Boolean).map(glossaryWords),
    subject: node.dataset.subject}));
  let announcement;
  let results = [], page = 1;

  function renderResults(announce) {
    clearTimeout(announcement);
    const count = results.length;
    const lastPage = Math.max(1, Math.ceil(count / pageSize));
    page = Math.max(1, Math.min(page, lastPage));
    const start = (page - 1) * pageSize;
    const items = results.slice(start, start + pageSize);
    for (const {node} of entries) node.hidden = true;
    for (const {node} of items) {
      node.hidden = false;
      list.append(node);
    }
    matches.hidden = count === 0;
    pager.hidden = lastPage === 1;
    previous.disabled = page === 1;
    next.disabled = page === lastPage;
    pageLabel.textContent = "Page " + page + " of " + lastPage;
    const active = glossaryWords(query.value) || subject.value;
    let message = !active ? "Search all " + entries.length + " terms, or browse below." : count
      ? count + (count === 1 ? " matching term." : " matching terms.")
      : "No matching terms. Try fewer words or choose All subjects.";
    if (lastPage > 1) message += " Showing " + (start + 1) + "–" + (start + items.length) + ".";
    if (announce) announcement = setTimeout(() => { status.textContent = message; }, 180);
    else status.textContent = message;
  }

  function updateAddress(push = false, showResults = false) {
    const url = new URL(location.href);
    for (const [key, value] of [["q", query.value.trim()], ["subject", subject.value], ["lookup_page", page > 1 ? page : ""]]) {
      if (value) url.searchParams.set(key, value); else url.searchParams.delete(key);
    }
    if (showResults) url.hash = title.id;
    else if (!results.length && url.hash === "#" + title.id) url.hash = glossary.id;
    if (url.href === location.href) return;
    if (push) history.pushState(history.state, "", url);
    else history.replaceState(history.state, "", url);
  }

  function lookup(announce = true, requestedPage = 1) {
    const phrase = glossaryWords(query.value);
    const words = phrase.split(/\s+/).filter(Boolean);
    results = phrase || subject.value ? entries
      .filter(entry => (!subject.value || entry.subject === subject.value) && words.every(word => entry.text.includes(word)))
      .map(entry => ({node: entry.node, rank: glossaryRank(entry, phrase, words)}))
      .sort((a, b) => a.rank - b.rank) : []; // Ties preserve alphabetical order.
    page = requestedPage;
    renderResults(announce);
    updateAddress();
    return results.length;
  }
  function focusResults() {
    title.focus({preventScroll: true});
    status.scrollIntoView();
  }
  function changePage(direction) {
    const target = page + direction;
    if (target < 1 || target > Math.ceil(results.length / pageSize)) return;
    updateAddress(false, true);
    page = target;
    renderResults(false);
    updateAddress(true, true);
    focusResults();
  }

  function restoreLookup() {
    const params = new URL(location.href).searchParams;
    query.value = params.get("q") || "";
    const selected = params.get("subject") || "";
    subject.value = Array.from(subject.options).some(option => option.value === selected) ? selected : "";
    const requested = params.get("lookup_page");
    lookup(false, /^\d+$/.test(requested || "") && Number.isSafeInteger(Number(requested)) ? Number(requested) : 1);
  }
  window.addEventListener("popstate", restoreLookup);
  query.addEventListener("input", () => lookup());
  subject.addEventListener("change", () => lookup(false));
  form.addEventListener("submit", event => {
    event.preventDefault();
    if (lookup(false)) {
      updateAddress(false, true);
      focusResults();
    }
  });
  previous.addEventListener("click", () => changePage(-1));
  next.addEventListener("click", () => changePage(1));
  // Keep the query and page as the Back destination when a reader opens a term.
  list.addEventListener("click", event => {
    if (event.defaultPrevented || event.button || event.ctrlKey || event.metaKey || event.shiftKey || event.altKey) return;
    if (event.target.closest("h4 a")) updateAddress(false, true);
  });
  form.addEventListener("reset", event => {
    event.preventDefault();
    query.value = subject.value = "";
    lookup(false);
    query.focus();
  });
  // The complete reference and every original anchor remain available below.
  form.hidden = status.hidden = false;
  restoreLookup();
}

// The section reader reuses the complete reference nodes in both views.
// Without this enhancement every subject and term remains ordinary HTML.
const glossaryBrowser = document.querySelector("#glossary-browser");
if (glossaryBrowser) {
  const controls = document.querySelector("#glossary-controls");
  const overview = document.querySelector("#glossary-overview");
  const panels = document.querySelector("#glossary-panels");
  const readingControls = document.querySelector("#glossary-reading-controls");
  const sectionPicker = document.querySelector("#glossary-section");
  const termPicker = document.querySelector("#glossary-term");
  const termPickerBox = document.querySelector("#glossary-term-picker");
  const position = document.querySelector("#glossary-position");
  const search = document.querySelector("#glossary-search");
  const resume = document.querySelector("#glossary-resume");
  const resumeLink = document.querySelector("#glossary-resume-link");
  const pathList = document.querySelector("#glossary-paths");
  const pathLinks = document.querySelector("#glossary-path-links");
  const pathNotes = document.querySelector("#glossary-path-notes");
  const modeButtons = ["long", "slides"].map(mode => document.querySelector("#glossary-view-" + mode));
  const steps = Array.from(glossaryBrowser.querySelectorAll(".glossary-step-controls"));
  const groups = Array.from(panels.querySelectorAll("[data-glossary-panel]"), panel => ({
    node: panel, id: panel.dataset.glossaryPanel, title: panel.dataset.title,
    terms: Array.from(panel.querySelectorAll("[data-glossary-term]"))
  }));
  const termsById = new Map(groups.flatMap((group, groupIndex) =>
    group.terms.map((term, index) => [term.dataset.glossaryTerm, {term, groupIndex, index}])));
  const paths = new Map(Array.from(pathList.querySelectorAll("[data-glossary-path]"), ({dataset}) => {
    const entries = dataset.terms.split(" ").map(id => termsById.get(id)).filter(Boolean);
    return [dataset.glossaryPath, {id: dataset.glossaryPath, title: dataset.title, notes: dataset.notes, entries}];
  }));
  let mode = "long", selected = -1, current = 0, pickerSection = "";
  let path = null;
  let scrollTimer;

  function savedMode() {
    try { return localStorage.getItem("glossary-view") === "slides" ? "slides" : "long"; }
    catch { return "long"; }
  }
  function rememberMode() {
    try { localStorage.setItem("glossary-view", mode); } catch { /* Reading works without storage. */ }
  }
  function hashTarget(hash) {
    try { return document.getElementById(decodeURIComponent(hash.replace(/^#/, ""))); }
    catch { return null; }
  }
  function locate(target) {
    const panel = target?.closest("[data-glossary-panel]");
    const group = groups.findIndex(group => group.node === panel);
    const term = target?.closest("[data-glossary-term]");
    return {group, term: group >= 0 ? Math.max(0, groups[group].terms.indexOf(term)) : 0};
  }
  function rememberTerm() {
    if (selected < 0) return;
    try {
      localStorage.setItem("glossary-last-term", groups[selected].terms[current].dataset.glossaryTerm);
      localStorage.setItem("glossary-last-path", path?.id || "");
    }
    catch { /* Reading works without storage. */ }
  }
  function updateResume() {
    let id, lastPath;
    try {
      id = localStorage.getItem("glossary-last-term");
      lastPath = paths.get(localStorage.getItem("glossary-last-path"));
    } catch { /* Storage is optional. */ }
    const target = id && document.getElementById(id);
    const term = target?.closest?.("[data-glossary-term]");
    resume.hidden = !term;
    if (!term) return;
    const canResumePath = lastPath?.entries.some(entry => entry.term === term);
    resumeLink.href = (canResumePath ? "?view=slides&path=" + encodeURIComponent(lastPath.id) : "")
      + "#" + encodeURIComponent(id);
    resumeLink.textContent = "Continue reading: " + term.dataset.title;
  }
  function termInView() {
    const terms = groups[selected].terms;
    const toolbar = controls.getBoundingClientRect();
    // A sticky toolbar can cover the bottom of the preceding entry.
    const top = toolbar.top <= 1 ? Math.max(0, toolbar.bottom) : 0;
    const readingLine = Math.min(top + 72, window.innerHeight - 1);
    const index = terms.findIndex(term => {
      const rect = term.getBoundingClientRect();
      return rect.bottom > readingLine && rect.top < window.innerHeight;
    });
    return index < 0 ? current : index;
  }
  function render() {
    const group = groups[selected];
    const active = group?.terms[current];
    const pathIndex = path?.entries.findIndex(entry => entry.term === active);
    overview.hidden = !!group;
    panels.hidden = !group;
    pathList.hidden = !!group;
    readingControls.hidden = !group;
    termPickerBox.hidden = !group;
    pathLinks.hidden = !path;
    if (path) pathNotes.href = "#" + path.notes;
    sectionPicker.value = group?.id || "";
    glossaryBrowser.dataset.view = mode;
    modeButtons.forEach((button, i) => button.setAttribute("aria-pressed", String(mode === ["long", "slides"][i])));
    groups.forEach((item, i) => {
      item.node.hidden = i !== selected;
      item.terms.forEach((term, index) => { term.hidden = mode === "slides" && index !== current; });
    });
    if (group) {
      const menuKey = path ? "path:" + path.id : group.id;
      if (pickerSection !== menuKey) {
        const choices = path ? path.entries.map(entry => entry.term) : [...group.terms]
          .sort((a, b) => a.dataset.title.localeCompare(b.dataset.title, "en"));
        termPicker.replaceChildren(...choices.map(term => {
          const option = document.createElement("option");
          option.value = term.dataset.glossaryTerm;
          option.textContent = term.dataset.title;
          return option;
        }));
        pickerSection = menuKey;
      }
      termPicker.value = active.dataset.glossaryTerm;
      position.textContent = path
        ? path.title + " · Step " + (pathIndex + 1) + " of " + path.entries.length
        : mode === "slides"
        ? group.title + " · Term " + (current + 1) + " of " + group.terms.length
        : group.title + " · " + group.terms.length + " terms · Long view";
    } else {
      position.textContent = "";
      updateResume();
    }
    steps.forEach(nav => {
      nav.hidden = !group;
      const previous = nav.querySelector("[data-glossary-previous]");
      const next = nav.querySelector("[data-glossary-next]");
      if (path) {
        previous.disabled = pathIndex === 0;
        next.disabled = pathIndex === path.entries.length - 1;
        previous.textContent = "← Previous step";
        next.textContent = "Next step →";
        return;
      }
      previous.disabled = selected === 0 && (mode === "long" || current === 0);
      next.disabled = selected === groups.length - 1 && (mode === "long" || current === group?.terms.length - 1);
      previous.textContent = mode === "slides" && current > 0 ? "← Previous term" : "← Previous section";
      next.textContent = mode === "slides" && current < (group?.terms.length || 0) - 1 ? "Next term →" : "Next section →";
    });
  }
  function reveal(hash, pathId = new URL(location.href).searchParams.get("path")) {
    const target = hashTarget(hash);
    const found = locate(target);
    selected = found.group;
    current = found.term;
    const candidate = paths.get(pathId);
    const term = target?.closest("[data-glossary-term]");
    path = mode === "slides" && candidate?.entries.some(entry => entry.term === term) ? candidate : null;
    if (found.group >= 0) search.open = false;
    for (let parent = target; parent; parent = parent.parentElement) {
      if (parent.tagName === "DETAILS") parent.open = true;
    }
    render();
    if (term) rememberTerm();
    return target;
  }
  function restore() {
    const url = new URL(location.href);
    const params = url.searchParams;
    mode = ["long", "slides"].includes(params.get("view")) ? params.get("view") : savedMode();
    if (params.get("view") !== mode) {
      params.set("view", mode);
      history.replaceState(null, "", url);
    }
    if (location.hash) reveal(location.hash);
    else {
      selected = groups.findIndex(group => group.id === params.get("section"));
      current = 0;
      path = null;
      render();
    }
    if (selected < 0 && (params.get("q") || params.get("subject"))) search.open = true;
  }
  function go(groupIndex, termIndex, focus = true, sectionHeading = false) {
    selected = groupIndex;
    current = termIndex;
    const group = groups[selected];
    const id = sectionHeading ? group.id : group.terms[current].dataset.glossaryTerm;
    const url = new URL(location.href);
    url.searchParams.set("view", mode);
    if (path) {
      url.searchParams.set("path", path.id);
      url.searchParams.delete("section");
    } else {
      url.searchParams.delete("path");
      url.searchParams.set("section", group.id);
    }
    url.hash = id;
    history.pushState(null, "", url);
    search.open = false;
    render();
    rememberTerm();
    const heading = sectionHeading ? group.node.querySelector("h2") : group.terms[current].querySelector("h3");
    if (focus) {
      heading.setAttribute("tabindex", "-1");
      heading.focus({preventScroll: true});
    }
    heading.scrollIntoView({block: "start"});
  }
  function step(direction) {
    if (selected < 0) return;
    if (path) {
      const position = path.entries.findIndex(entry => entry.groupIndex === selected && entry.index === current);
      const next = path.entries[position + direction];
      if (next) go(next.groupIndex, next.index);
      return;
    }
    const count = groups[selected].terms.length;
    if (mode === "slides" && current + direction >= 0 && current + direction < count) go(selected, current + direction);
    else if (selected + direction >= 0 && selected + direction < groups.length) {
      const next = selected + direction;
      go(next, mode === "slides" && direction < 0 ? groups[next].terms.length - 1 : 0, true, mode === "long");
    }
  }
  modeButtons.forEach((button, index) => button.addEventListener("click", () => {
    const nextMode = ["long", "slides"][index];
    if (nextMode === mode) return;
    if (selected >= 0 && nextMode === "slides") current = termInView();
    path = null;
    mode = nextMode;
    rememberMode();
    if (selected >= 0) go(selected, current, false);
    else {
      const url = new URL(location.href);
      url.searchParams.delete("path");
      url.searchParams.set("view", mode);
      history.pushState(null, "", url);
      render();
    }
  }));
  sectionPicker.addEventListener("change", () => {
    const next = groups.findIndex(group => group.id === sectionPicker.value);
    path = null;
    if (next >= 0) go(next, 0, true, true);
    else {
      const url = new URL(location.href);
      url.searchParams.delete("section");
      url.searchParams.delete("path");
      url.hash = "glossary-sections";
      history.pushState(null, "", url);
      reveal(url.hash);
      document.querySelector("#glossary-sections").focus();
    }
  });
  termPicker.addEventListener("change", () => {
    const next = termsById.get(termPicker.value);
    if (next && (path ? path.entries.includes(next) : next.groupIndex === selected)) go(next.groupIndex, next.index);
  });
  window.addEventListener("scroll", () => {
    clearTimeout(scrollTimer);
    if (selected < 0 || mode !== "long") return;
    scrollTimer = setTimeout(() => {
      if (selected < 0 || mode !== "long") return;
      const activeTerm = termInView();
      if (activeTerm === current) return;
      current = activeTerm;
      termPicker.value = groups[selected].terms[current].dataset.glossaryTerm;
      rememberTerm();
    }, 150);
  }, {passive: true});
  steps.forEach(nav => {
    nav.querySelector("[data-glossary-previous]").addEventListener("click", () => step(-1));
    nav.querySelector("[data-glossary-next]").addEventListener("click", () => step(1));
  });
  panels.addEventListener("keydown", event => {
    if (mode !== "slides" || event.altKey || event.ctrlKey || event.metaKey ||
        event.target.closest("a,button,input,select,textarea,summary,[contenteditable]")) return;
    if (event.key === "ArrowLeft" || event.key === "ArrowRight") {
      event.preventDefault();
      step(event.key === "ArrowLeft" ? -1 : 1);
    }
  });
  // Reveal before reader.js moves focus: its link handler also uses pushState,
  // which does not emit hashchange. Preserve modified-click browser behavior.
  document.addEventListener("click", event => {
    if (event.defaultPrevented || event.button || event.ctrlKey || event.metaKey || event.shiftKey || event.altKey) return;
    const link = event.target.closest("a[href]");
    if (!link || link.hasAttribute("download") || (link.target && link.target !== "_self")) return;
    const url = new URL(link.href, location.href);
    if (url.origin !== location.origin || url.pathname !== location.pathname || !url.hash) return;
    if (link.hasAttribute("data-glossary-path") || link === resumeLink && url.searchParams.has("path")) {
      const destination = termsById.get(hashTarget(url.hash)?.id);
      const chosen = paths.get(url.searchParams.get("path"));
      if (!destination || !chosen?.entries.includes(destination)) return;
      event.preventDefault();
      mode = "slides";
      path = chosen;
      go(destination.groupIndex, destination.index);
    } else if (url.search === location.search) {
      reveal(url.hash, url.searchParams.get("path"));
    }
  }, {capture: true});
  window.addEventListener("hashchange", restore);
  window.addEventListener("popstate", restore);
  restore();
  controls.hidden = false;
  glossaryBrowser.classList.add("glossary-ready");
}
