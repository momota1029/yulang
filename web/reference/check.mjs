// Verify the final Pages artifact, including generated IDs and clean URLs.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { projects } from "./projects.mjs";
import { lookup, prepareIndex } from "./lookup.mjs";

const read = url => readFileSync(url, "utf8");
const sources = new Map();
const chapterText = (lang, name) => read(new URL("./.generated/" + lang + "/" + name + ".md", import.meta.url));

// Every example, including expected output and embedded Yumark, must reach
// the highlighter verbatim. The article program itself precedes the fences.
const fence = /^```[^\n]*\n[\s\S]*?^```$/gm;
const listings = text => text.replaceAll("\r\n", "\n").match(fence) || [];
function checkManuscript(lang, name, html) {
  const source = new URL("./" + lang + "/reference/" + name + ".yu", import.meta.url);
  const program = read(source);
  const rendered = chapterText(lang, name);
  assert.deepEqual(listings(rendered), listings(program), source.pathname);
  // A reshaped dash in a table separator turns the whole table into prose.
  const tables = [...program.replace(fence, "").matchAll(/^\\columns\((\d+)\)$/gm)];
  const heads = [...html.matchAll(/<thead>([\s\S]*?)<\/thead>/g)];
  assert.deepEqual(heads.map(h => h[1].match(/<th\b/g)?.length), tables.map(t => Number(t[1])), source.pathname);
}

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
      checkManuscript(lang, name.replace(/\.html$/, ""), html);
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
    ["ＣＳＶ", "dataframes"], ["numeric_column", "numeric"], ["..<", "collections"], ["$x", "control"],
    ["::", "modules"], [":", "functions"], ["+", "operators"], ["|", "functions"],
    ["\\.meth", "functions"], ["\\.", "functions"], ["$", "control"], ["&", "control"],
    ["!=", "operators"], ["xs[1..]", "collections"], ["['e]", "types"],
    [ja ? "REPL 改行" : "REPL block", "cli"], ["Playground REPL", "cli"],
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
    ["interpolate_at", "dataframes", "interpolate_at"],
    ["annotate_samples", "matrices", "annotate_samples"],
    ["geom_encircle", "first-chart", "geom_encircle"],
    ["sprite_at", "sprites", "sprite_at"],
    ["fold_music", "music", "fold_music"],
    ["\\hits", "first-sync", "hits"],
  ]) {
    const topic = lookup(index, term).topics[0];
    assert.equal(topic?.link.split("#")[0], page + ".html", lang + " " + term);
    const entry = lookup(index, symbol).declarations.find(row => row.name === symbol);
    assert.ok(entry?.doc, lang + " " + symbol);
    assert.equal(/[ぁ-んァ-ヶ一-龯]/u.test(entry.doc), ja, lang + " " + symbol);
  }
  for (const [file, name, owner] of [
    ["io/net.yu", "accept", "server"], ["text/bytes.yu", "bytes"], ["text/config.yu", "section"],
    ["text/parse.yu", "parse"], ["text/str.yu", "ref"],
    ["text/str.yu", "char"], ["text/str.yu", "to_string", "char"], ["text/str.yu", "index_raw"],
  ]) {
    const entry = index.declarations.find(row => row.file === file && row.name === name && row.owner === owner);
    assert.ok(entry?.doc, file);
    assert.equal(/[ぁ-んァ-ヶ一-龯]/u.test(entry.doc), ja, lang + " " + file);
  }
  const gallery = pages.get("gallery.html");
  assert.equal(lookup(index, ja ? "作品集" : "gallery").topics[0]?.link, "gallery.html");
  for (const [chapter, name] of Object.entries(projects)) {
    const link = base + chapter + ".html";
    const listing = "examples/" + name;
    assert.ok(gallery.includes('href="' + link + '"'), link);
    const page = pages.get(chapter + ".html");
    for (const html of [gallery, page]) {
      assert.ok(html.includes('href="' + base + listing + '"'), listing);
      assert.ok(html.includes('download="' + name + '"'), name);
    }
    const source = chapterText(lang, chapter);
    assert.ok(source.includes("```yuami-fragment\n" + file(listing) + "```"), listing);
    assert.ok(page.includes('href="' + base + 'gallery.html"'), chapter);
    const media = new Set([...page.matchAll(/(?:src|href|poster)="(\/reference\/previews\/[^"]+)"/g)]
      .map(match => match[1]));
    assert.ok(media.size, chapter);
    for (const path of media) {
      assert.ok(gallery.includes('"' + path + '"'), path);
      assert.ok(readFileSync(new URL("../dist" + path, import.meta.url)).length, path);
    }
  }
  const cli = pages.get("cli.html");
  for (const name of ["main.yu", "api.html"]) {
    assert.ok(cli.includes('href="' + base + 'examples/' + name + '"'), name);
  }
  const sample = chapterText(lang, "cli");
  assert.ok(sample.includes("```yuami-fragment\n" + file("examples/main.yu") + "```"));
  const api = file("examples/api.html");
  assert.ok(api.includes("list 'a -&gt; (opt 'a, opt 'a)"));
  assert.ok(api.includes("<strong>" + (ja ? "先頭と末尾" : "first and last") + "</strong>"));
  const split = lookup(index, "STD::text::str::split_once").declarations[0];
  assert.equal(split.name, "split_once");
  assert.equal(split.type, "str -> str -> opt (str, str)");
  const byType = lookup(index, "list 'a -> opt 'a").declarations;
  for (const name of ["first", "last"]) {
    assert.ok(byType.some(row => row.file === "data/list.yu" && !row.owner && row.name === name && row.exact));
  }
  assert.ok(!byType.some(row => row.file === "data/list.yu" && row.owner === "list" && row.name === "first" && !row.type));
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
  return chapterText(lang, name.replace(/\.html$/, "")).split(/^## /m).map(section => ({
    fences: section.match(/^```\S+$/gm) || [],
    links: [...section.matchAll(/\]\(([^)]+)\)/g)]
      .map(match => match[1].replace("yuami.momota.pw/ja/guide/", "yuami.momota.pw/guide/")).sort(),
  }));
}
for (const name of en.pages.keys()) assert.deepEqual(structure("en", name), structure("ja", name), name);
