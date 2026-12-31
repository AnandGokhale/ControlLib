#!/usr/bin/env node
// Search the library from the command line, with the ranking of the website's search page.
//
// Usage (from anywhere):  node scripts/search.js [-n COUNT] [--kind definition|theorem] QUERY
//
//   node scripts/search.js comparison lemma
//   node scripts/search.js -n 10 --kind definition input-to-state
//
// Prints, for each result, its Lean name, kind, file and line, its title, its statement in English
// with the mathematics in TeX, and its textbook reference; for a declaration without a blueprint
// node, its docstring. When no result has every word of the query, it prints the results that lack
// the fewest words, each with the words it lacks. It searches the public declarations, in the
// index written by scripts/build_site_index.py, and writes that index again first when a Lean file
// is newer than it (a few seconds; Lean is not run).

const fs = require("fs");
const path = require("path");
const { spawnSync } = require("child_process");

const ROOT = path.resolve(__dirname, "..");
const INDEX = path.join(ROOT, "home_page", "assets", "search-index.json");
const GENERATOR = path.join(ROOT, "scripts", "build_site_index.py");
const { prepare, search, NOT_STATEMENT_MARKUP } =
  require(path.join(ROOT, "home_page", "assets", "js", "search.js"));

const USAGE = "usage: node scripts/search.js [-n COUNT] [--kind definition|theorem] QUERY";

function fail(message) {
  console.error(message);
  process.exit(2);
}

// What the generator reads: the Lean sources, the outline and macros of the blueprint, itself.
function newestInput() {
  let newest = fs.statSync(GENERATOR).mtimeMs;
  const visit = (folder) => {
    for (const entry of fs.readdirSync(folder, { withFileTypes: true })) {
      const file = path.join(folder, entry.name);
      if (entry.isDirectory()) visit(file);
      else if (/\.(lean|tex)$/.test(entry.name)) {
        newest = Math.max(newest, fs.statSync(file).mtimeMs);
      }
    }
  };
  visit(path.join(ROOT, "ControlLib"));
  visit(path.join(ROOT, "blueprint", "src"));
  return newest;
}

function loadIndex() {
  const current = fs.existsSync(INDEX) && fs.statSync(INDEX).mtimeMs >= newestInput();
  if (!current) {
    // the generator's report goes to the people who build the site, not to a search
    const run = spawnSync("python3", [GENERATOR], { stdio: ["ignore", "ignore", "inherit"] });
    if (run.status !== 0) {
      if (!fs.existsSync(INDEX)) {
        fail("scripts/build_site_index.py failed: there is no index to search");
      }
      console.error("scripts/build_site_index.py failed: searching the index of an earlier run");
    }
  }
  return prepare(JSON.parse(fs.readFileSync(INDEX, "utf8")));
}

// A statement as lines of text: paragraphs and list items one per line, the mathematics in TeX,
// and after each link to another result the Lean name of that result.
function statementLines(markup, index) {
  if (NOT_STATEMENT_MARKUP.test(markup)) return [markup];
  const lines = [];
  const lists = [];
  let prefix = "", line = "", linked = null;
  const flush = () => {
    const text = line.replace(/\s+/g, " ").trim();
    if (text) lines.push(prefix + text);
    prefix = "  ".repeat(lists.length);
    line = "";
  };
  for (const part of markup.split(/(<[^>]*>)/)) {
    if (!part.startsWith("<")) {
      line += part.replace(/&lt;/g, "<").replace(/&gt;/g, ">").replace(/&quot;/g, '"')
        .replace(/&amp;/g, "&");
    } else if (part.startsWith("<ol") || part === "<ul>") {
      flush();
      lists.push({ count: 0, mark: part === "<ul>" ? "-" : part === "<ol>" ? "number" : "" });
    } else if (part === "</ol>" || part === "</ul>") {
      flush();
      lists.pop();
      prefix = "  ".repeat(lists.length);
    } else if (part === "<li>") {
      flush();
      const list = lists[lists.length - 1];
      list.count += 1;
      const mark = list.mark === "number" ? `${list.count}. ` : list.mark ? `${list.mark} ` : "";
      prefix = "  ".repeat(lists.length - 1) + mark;
    } else if (part === "<p>" || part === "</p>" || part === "</li>") {
      flush();
    } else if (part.startsWith("<a ")) {
      linked = index.byLabel.get(part.slice('<a data-ref="'.length, -2));
    } else if (part === "</a>") {
      if (linked) line += ` (${linked.name})`;
      linked = null;
    } else if (part === "<code>" || part === "</code>") {
      line += "`";
    }
  }
  flush();
  return lines;
}

function reference(index, [source, item]) {
  const s = index.sources[source];
  const text = s ? `${s.author}, ${s.title} (${s.edition}), ${item}` : item;
  return `Reference: ${text}${text.endsWith(".") ? "" : "."}`;
}

function main() {
  const words = [];
  let count = 5, kind;
  const args = process.argv.slice(2);
  while (args.length) {
    const arg = args.shift();
    if (arg === "-n") count = Number(args.shift());
    else if (arg === "--kind") kind = args.shift();
    else if (arg === "-h" || arg === "--help") { console.log(USAGE); return; }
    else words.push(arg);
  }
  if (!words.length || !(count >= 1) || ![undefined, "definition", "theorem"].includes(kind)) {
    fail(USAGE);
  }
  const query = words.join(" ");
  const index = loadIndex();
  const found = search(index, query, { kind });
  if (!found.length) {
    console.log(`No results for "${query}": no title, Lean name, statement or docstring has any `
      + "of its words.");
    return;
  }
  if (found[0].missing.length) {
    console.log(`No result has every word of "${query}". The closest, each with the words it `
      + "lacks:\n");
  }
  for (const { row, missing } of found.slice(0, count)) {
    console.log(`${row.name}  [${row.env}]  ${row.file}:${row.line}`);
    if (missing.length) console.log(`  (without: ${missing.join(" ")})`);
    if (row.title) console.log(`  ${row.title}`);
    for (const line of statementLines(row.statement || "", index)) console.log(`    ${line}`);
    for (const ref of row.refs || []) console.log(`    ${reference(index, ref)}`);
    console.log("");
  }
  const shown = Math.min(count, found.length);
  console.log(found.length > shown
    ? `${shown} of ${found.length} results; -n ${Math.min(found.length, 4 * count)} shows more.`
    : `${shown} ${shown === 1 ? "result" : "results"}.`);
}

main();
