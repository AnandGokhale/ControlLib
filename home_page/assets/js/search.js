// Search over the index written by scripts/build_site_index.py (assets/search-index.json).
//
// Matching: every word of the query must occur in the title, the Lean name, the statement or the
// docstring of a result. Words such as "of" and "the" are ignored; words shorter than four
// letters must match a whole word, longer ones may match part of a word. When no result has
// every word, the results that lack the fewest words are given, each with the words it lacks.
//
// Ranking: each word scores in the best field where it occurs (title 8, Lean name 4,
// statement 2, docstring 1), twice that for a whole-word match; the score of a result is the
// average over the words. The whole query occurring as a phrase adds three times the weight of
// the field, and a title that is exactly the query adds the weight of the title once more.
// Theorems and definitions get one extra point, and the declaration whose Lean name is the query
// gets ten.

const WEIGHT = { title: 8, name: 4, statement: 2, doc: 1 };
const FIELDS = Object.keys(WEIGHT);
const STOP = new Set(["a", "an", "and", "for", "in", "is", "of", "on", "or", "the", "to", "with"]);
const BOOST = { theorem: 1, definition: 1, proposition: 0.5, corollary: 0.5 };
const PAGE = 50;
// As on the pages of the blueprint, which write their mathematics the same way.
const MATHJAX = "https://cdn.jsdelivr.net/npm/mathjax@3/es5/tex-chtml.js";
const INLINE_MATH = [["$", "$"], ["\\(", "\\)"]];
// The only markup a statement may contain: see statement_html in scripts/build_site_index.py.
const NOT_STATEMENT_MARKUP =
  /<(?!\/?(?:p|em|ol|ul|li|code)>|\/(?:span|a)>|ol class="labelled">|span class="label">|a data-ref="[^"<>]*">)/;

// Lower case, no diacritics, every run of other characters one space ("Grönwall–Bellman" and
// "gronwall bellman" agree). scripts/build_site_index.py normalises the docstrings the same way.
function normalise(text) {
  return text.normalize("NFKD").replace(/\p{M}+/gu, "").toLowerCase()
    .replace(/[^\p{L}\p{N}]+/gu, " ").trim();
}

// "ContinuousSystem.IsContractingOn" also matches "is contracting on".
function nameText(name) {
  return normalise(name) + " " + normalise(name.replace(/([a-z0-9])([A-Z])/g, "$1 $2"));
}

// The words of a statement: its HTML without the tags and without the names of TeX commands.
function statementText(markup) {
  const text = markup.replace(/<[^>]*>/g, " ")
    .replace(/&lt;/g, "<").replace(/&gt;/g, ">").replace(/&quot;/g, '"').replace(/&amp;/g, "&");
  return normalise(text.replace(/\\[A-Za-z]+/g, " "));
}

function prepare(index) {
  index.byLabel = new Map();
  for (const row of index.rows) {
    if (row.label) index.byLabel.set(row.label, row);
    row.text = {
      title: ` ${normalise(row.title || "")} `,
      name: ` ${nameText(row.name)} `,
      statement: ` ${statementText(row.statement || "")} `,
      doc: ` ${row.doc || ""} `,
    };
  }
  return index;
}

// The score of `row` and the words it lacks; null when it lacks more than `allowed` of them.
function score(row, words, allowed) {
  let needed = words.filter((w) => !STOP.has(w));
  if (!needed.length) needed = words;
  let total = 0;
  const missing = [];
  for (const word of needed) {
    let best = 0;
    for (const field of FIELDS) {
      const text = row.text[field];
      const quality = text.includes(` ${word} `) ? 2 : word.length >= 4 && text.includes(word) ? 1 : 0;
      best = Math.max(best, quality * WEIGHT[field]);
    }
    if (!best) {
      missing.push(word);
      if (missing.length > allowed || missing.length === needed.length) return null;
    }
    total += best;
  }
  const phrase = ` ${words.join(" ")} `;
  let bonus = 0;
  for (const field of FIELDS) {
    if (row.text[field].includes(phrase)) bonus = Math.max(bonus, 3 * WEIGHT[field]);
  }
  if (row.text.title === phrase) bonus += WEIGHT.title;
  return { score: total / needed.length + bonus, missing };
}

// Rows matching `query`, best first, as `{ row, score, missing }`. `missing` is empty: the row
// has every word. Only when no row has every word, the rows that lack the fewest words are
// returned, each with the words it lacks in `missing`.
// `options.kind`: "definition" or "theorem" (everything that is not a definition);
// `options.chapter`: an entry of `index.chapters`, for its results only.
function search(index, query, options = {}) {
  const words = normalise(query).split(" ").filter(Boolean);
  if (!words.length) return [];
  const exact = query.trim();
  const { kind, chapter } = options;
  let found = [], allowed = 0;
  for (const row of index.rows) {
    if (chapter && !(row.page >= chapter.first && row.page <= chapter.last)) continue;
    if (kind === "definition" && row.env !== "definition") continue;
    if (kind === "theorem" && row.env === "definition") continue;
    const hit = score(row, words, found.length ? allowed : Infinity);
    if (!hit) continue;
    if (!found.length || hit.missing.length < allowed) {
      found = [];
      allowed = hit.missing.length;
    }
    if (row.name === exact || row.name.endsWith("." + exact)) hit.score += 10;
    found.push({ row, score: hit.score + (BOOST[row.env] || 0), missing: hit.missing });
  }
  // equal scores: the shorter title first, and a result without a title after those with one
  const length = (hit) => (hit.row.title || "").length || Infinity;
  found.sort((x, y) => y.score - x.score
    || (length(x) === length(y) ? 0 : length(x) - length(y))
    || (x.row.name < y.row.name ? -1 : 1));
  return found;
}

// ---------------------------------------------------------------------------------------------
// The page
// ---------------------------------------------------------------------------------------------

function element(tag, attributes = {}, ...children) {
  const node = document.createElement(tag);
  for (const [key, value] of Object.entries(attributes)) node.setAttribute(key, value);
  node.append(...children);
  return node;
}

// Text with `code` and *emphasis* as elements; everything else is text.
function inline(text) {
  const nodes = [];
  for (const part of text.split(/(`[^`]+`|\*[^*\s](?:[^*]*[^*\s])?\*)/)) {
    if (part.length > 2 && part.startsWith("`") && part.endsWith("`")) {
      nodes.push(element("code", {}, part.slice(1, -1)));
    } else if (part.length > 2 && part.startsWith("*") && part.endsWith("*")) {
      nodes.push(element("em", {}, part.slice(1, -1)));
    } else if (part) {
      nodes.push(part);
    }
  }
  return nodes;
}

function page({ index, base, repository }) {
  const docs = (row) => `${base}docs/find/?pattern=${encodeURIComponent(row.name)}#doc`;
  const blueprint = (row) =>
    `${base}blueprint/sect${String(row.page).padStart(4, "0")}.html#${encodeURI(row.label)}`;

  // The statement is HTML written by the script from a fixed list of tags, the rest escaped.
  // Anything else is shown as text.
  function statement(row) {
    const node = element("div", { class: "statement" });
    if (NOT_STATEMENT_MARKUP.test(row.statement)) {
      node.textContent = row.statement;
      return node;
    }
    node.innerHTML = row.statement;
    for (const link of node.querySelectorAll("a[data-ref]")) {
      const target = index.byLabel.get(link.dataset.ref);
      if (target) link.href = target.page ? blueprint(target) : docs(target);
    }
    return node;
  }

  function reference([source, item]) {
    if (source < 0) return element("span", {}, ...inline(item));
    const s = index.sources[source];
    // only some books have a page: see BOOK_PAGES in scripts/build_site_index.py
    const title = s.page ? element("a", { href: `${base}textbooks/${s.slug}/` }, s.title) : s.title;
    return element("span", {}, `${s.author}, `, element("cite", {}, title),
      ` (${s.edition}), `, ...inline(item));
  }

  return function result({ row, missing }) {
    const source = `https://github.com/${repository}/blob/main/${row.file}#L${row.line}`;
    const item = element("li", {},
      element("h2", {}, element("a", { href: docs(row) }, row.title || row.name), " ",
        element("span", { class: "kind" }, row.env)));
    if (row.statement) item.append(statement(row));
    for (const ref of row.refs || []) {
      item.append(element("p", { class: "reference" }, reference(ref)));
    }
    const meta = element("p", { class: "meta" }, element("code", {}, row.name), " ",
      element("a", { href: source }, "Source"));
    if (row.page) meta.append(" ", element("a", { href: blueprint(row) }, "Statement and proof sketch"));
    item.append(meta);
    if (missing.length) {
      item.append(element("p", { class: "without" }, "Without: ",
        element("s", {}, missing.join(" "))));
    }
    return item;
  };
}

// MathJax with the configuration of the blueprint's pages and the blueprint's macros. It
// typesets what it is given, not the page.
function loadMathJax(macros) {
  window.MathJax = { tex: { inlineMath: INLINE_MATH, macros }, startup: { typeset: false } };
  return new Promise((resolve, reject) => {
    const script = element("script", { src: MATHJAX, async: "" });
    script.onload = () => window.MathJax.startup.promise.then(resolve, reject);
    script.onerror = reject;
    document.head.append(script);
  });
}

async function start() {
  const app = document.getElementById("search-app");
  const { base, repository } = app.dataset;
  const input = document.getElementById("search-input");
  const status = document.getElementById("search-status");
  const list = document.getElementById("search-results");
  const more = document.getElementById("search-more");
  const hint = document.getElementById("search-hint");
  const scope = document.getElementById("search-scope");
  const leanDocs = document.getElementById("search-lean-docs");
  const kinds = [...document.querySelectorAll("input[name=kind]")];
  const params = new URLSearchParams(location.search);
  input.value = params.get("q") || "";
  for (const box of kinds) box.checked = box.value === (params.get("kind") || "");

  let index;
  try {
    const response = await fetch(`${base}assets/search-index.json`);
    if (!response.ok) throw new Error(response.status);
    index = prepare(await response.json());
  } catch (error) {
    status.textContent = "The search index could not be loaded.";
    return;
  }
  const result = page({ index, base, repository });
  const chapter = index.chapters.find((c) => c.slug === params.get("chapter"));
  if (chapter) {
    scope.hidden = false;
    scope.querySelector("span").textContent = chapter.title;
  }
  // Without MathJax (offline, blocked) the statements stay readable as TeX.
  let typeset = loadMathJax(index.macros).catch(() => null);

  let found = [], shown = 0;
  function showMore() {
    const statements = [];
    for (const hit of found.slice(shown, shown + PAGE)) {
      const item = result(hit);
      statements.push(...item.querySelectorAll(".statement"));
      list.append(item);
    }
    shown = Math.min(shown + PAGE, found.length);
    more.hidden = shown >= found.length;
    list.setAttribute("aria-busy", "true");
    typeset = typeset.then(() => window.MathJax && window.MathJax.typesetPromise
      && window.MathJax.typesetPromise(statements.filter((node) => node.isConnected)))
      .catch(() => null).then(() => list.setAttribute("aria-busy", "false"));
  }
  function run() {
    const query = input.value.trim();
    const kind = (kinds.find((box) => box.checked) || {}).value || "";
    const url = new URLSearchParams();
    if (query) url.set("q", query);
    if (kind) url.set("kind", kind);
    if (chapter) url.set("chapter", chapter.slug);
    history.replaceState(null, "", url.toString() ? `?${url}` : location.pathname);
    leanDocs.href = `${base}docs/search.html?q=${encodeURIComponent(query)}`;
    scope.querySelector("a").href = query ? `?q=${encodeURIComponent(query)}` : location.pathname;
    found = query ? search(index, query, { kind, chapter }) : [];
    shown = 0;
    if (window.MathJax && window.MathJax.typesetClear) window.MathJax.typesetClear();
    list.replaceChildren();
    hint.hidden = Boolean(query);
    const count = found.length === 1 ? "1 result" : `${found.length} results`;
    status.textContent = !query ? "" : !found.length ? "No results"
      : found[0].missing.length ? `No result has every word. ${count} with most of them:` : count;
    showMore();
  }
  let pending;
  input.addEventListener("input", () => { clearTimeout(pending); pending = setTimeout(run, 150); });
  for (const box of kinds) box.addEventListener("change", run);
  input.form.addEventListener("submit", (event) => { event.preventDefault(); run(); });
  more.addEventListener("click", showMore);
  run();
}

if (typeof module !== "undefined") {
  module.exports = { normalise, statementText, prepare, search, NOT_STATEMENT_MARKUP };
} else {
  start();
}
