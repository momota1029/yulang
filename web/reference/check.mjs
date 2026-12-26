// Run on the built Pages artifact so aliases, generated IDs and links are checked together.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { lookup, prepareIndex } from "./lookup.mjs";

const root = new URL("../dist/ja/reference/", import.meta.url);
const read = file => readFileSync(new URL(file, root), "utf8");
const index = prepareIndex(JSON.parse(read("lookup.json")));
const pages = new Map();
for (const { link } of index.topics) {
  const [file, id] = link.split("#");
  if (!pages.has(file)) {
    const html = read(file);
    assert.equal(html, read(file.replace(/\.html$/, "/index.html")), file);
    pages.set(file, html);
  }
  if (id) assert.ok(pages.get(file).includes('id="' + id + '"'), link);
}

const sources = new Map();
for (const { file, line, header } of index.declarations) {
  if (!sources.has(file)) {
    const url = new URL("../../lib/std/" + file, import.meta.url);
    sources.set(file, readFileSync(url, "utf8").split(/\r?\n/));
  }
  const text = sources.get(file)[line - 1];
  assert.ok(header.startsWith("pub ") && text?.trimStart().startsWith(header.split("\n")[0]),
    file + ":" + line + " " + header);
}

for (const [term, page] of [
  ["ＣＳＶ", "numeric"], ["..<", "collections"], ["$x", "control"],
  ["::", "modules"], [":", "functions"], ["+", "operators"], ["|", "functions"],
  ["部分適用", "functions"], ["パイプライン", "functions"], ["--types", "cli"], [":type", "cli"],
]) {
  assert.ok(lookup(index, term).topics[0]?.link.startsWith(page + ".html#"), term);
}
const split = lookup(index, "STD::text::str::split_once").declarations[0];
assert.equal(split.name, "split_once");
assert.ok(split.doc.trim());
const results = lookup(index, "map リスト").declarations;
assert.ok(results.some(row => row.name === "map" && row.file === "data/list.yu"));
assert.ok(lookup(index, "list.map").declarations.some(row => row.owner === "list" && row.name === "map"));
assert.deepEqual(lookup(index, "no_such_reference_example"), { topics: [], declarations: [] });

console.log(pages.size, "chapters,", index.topics.length - pages.size, "sections,",
  index.declarations.length, "declarations");
