// Verify the final Pages artifact, including generated IDs and clean URLs.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { lookup, prepareIndex } from "./lookup.mjs";

const read = url => readFileSync(url, "utf8");
const sources = new Map();

function checkEdition(lang, base) {
  const root = new URL("../dist" + base, import.meta.url);
  const file = name => read(new URL(name, root));
  const index = prepareIndex(JSON.parse(file("lookup.json")));
  const alternate = JSON.parse(file("alternate.json"));
  const pages = new Map();
  for (const link of Object.keys(alternate)) {
    const [name, id] = link.split("#");
    if (!pages.has(name)) {
      const html = file(name);
      assert.ok(html.includes('lang="' + lang + '"'), name);
      for (const code of ["en", "ja"]) {
        assert.ok(html.includes('hreflang="' + code + '"'), name);
      }
      if (name !== "index.html") assert.ok(html === file(name.replace(/\.html$/, "/index.html")), name);
      pages.set(name, html);
    }
    if (id) assert.ok(pages.get(name).includes('id="' + id + '"'), link);
  }
  for (const { link } of index.topics) assert.ok(alternate[link], link);

  for (const { file, line, header } of index.declarations) {
    if (!sources.has(file)) {
      const url = new URL("../../lib/std/" + file, import.meta.url);
      sources.set(file, read(url).split(/\r?\n/));
    }
    const text = sources.get(file)[line - 1];
    assert.ok(header.startsWith("pub ") && text?.trimStart().startsWith(header.split("\n")[0]),
      file + ":" + line + " " + header);
  }

  const ja = lang === "ja";
  for (const [term, page] of [
    ["ＣＳＶ", "numeric"], ["..<", "collections"], ["$x", "control"],
    ["::", "modules"], [":", "functions"], ["+", "operators"], ["|", "functions"],
    [ja ? "部分適用" : "partial application", "functions"],
    [ja ? "パイプライン" : "pipeline", "functions"], ["--types", "cli"], [":type", "cli"],
  ]) {
    assert.ok(lookup(index, term).topics[0]?.link.startsWith(page + ".html#"), lang + " " + term);
  }
  for (const [term, page, symbol] of [
    [ja ? "文書" : "documents", "documents", "write_slides"],
    [ja ? "ゲーム" : "games", "games", "frame_timing"],
    [ja ? "音楽" : "music", "music", "read_score"],
    [ja ? "動画" : "video", "video", "write_movie"],
  ]) {
    const topic = lookup(index, term).topics[0];
    assert.equal(topic?.link.split("#")[0], page + ".html", lang + " " + term);
    const entry = lookup(index, symbol).declarations.find(row => row.name === symbol);
    assert.ok(entry?.doc, lang + " " + symbol);
    assert.equal(/[ぁ-んァ-ヶ一-龯]/u.test(entry.doc), ja, lang + " " + symbol);
  }
  const split = lookup(index, "STD::text::str::split_once").declarations[0];
  assert.equal(split.name, "split_once");
  assert.ok(split.doc.includes(ja ? "区切り" : "separator"));
  const results = lookup(index, ja ? "map リスト" : "map list").declarations;
  assert.ok(results.some(row => row.name === "map" && row.file === "data/list.yu"));
  assert.ok(lookup(index, "list.map").declarations.some(row => row.owner === "list" && row.name === "map"));
  assert.deepEqual(lookup(index, "no_such_reference_example"), { topics: [], declarations: [] });
  console.log(lang, pages.size, "pages,", index.topics.length, "searchable topics,",
    index.declarations.length, "declarations");
  return { alternate, pages };
}

const en = checkEdition("en", "/reference/");
const ja = checkEdition("ja", "/ja/reference/");
for (const [link, other] of Object.entries(en.alternate)) {
  assert.equal(ja.alternate[other], link);
}

// Keep the example/output pairs and the destinations of cross-references
// in sync while allowing idiomatic strings and different sentence order.
function structure(lang, name) {
  const url = new URL("./" + lang + "/reference/" + name.replace(/\.html$/, ".md"), import.meta.url);
  return read(url).split(/^## /m).map(section => ({
    fences: section.match(/^```\S+$/gm) || [],
    links: [...section.matchAll(/\]\(([^)]+)\)/g)]
      .map(match => match[1].replace("yulang.momota.pw/ja/guide/", "yulang.momota.pw/guide/")).sort(),
  }));
}
for (const name of en.pages.keys()) assert.deepEqual(structure("en", name), structure("ja", name), name);
