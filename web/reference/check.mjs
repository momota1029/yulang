// Verify the final Pages artifact, including generated IDs and clean URLs.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { fence, listings } from "../scripts/yumark.mjs";
import { projects } from "./projects.mjs";
import { lookup, prepareIndex } from "./lookup.mjs";

// A renamed variable must have one consistent spelling throughout the
// matched span. Concrete types, effect labels and weak variables stay distinct.
const signatures = ["'a -> 'a", "'a -> 'a1", "'_a -> '_a", "int -> int",
  "('a -> ['e] 'b) -> ['e] list 'b", "('a -> ['e] 'b) -> ['e1] list 'b"];
const fixture = prepareIndex({ topics: [], declarations: signatures.map((type, i) =>
  ({ file: "fixture.yu", name: "item" + i, type })) });
const names = query => lookup(fixture, query).declarations.map(row => row.name);
assert.deepEqual(names("'t->'t"), ["item0"]);
assert.deepEqual(names("'a -> 'b"), ["item1"]);
assert.deepEqual(names("'_t -> '_t"), ["item2"]);
assert.deepEqual(names("int->int"), ["item3"]);
assert.deepEqual(names("['effect] 'v)->['effect] list 'v"), ["item4"]);
assert.deepEqual(names("['x] 'v) -> ['y] list 'v"), ["item5"]);
assert.deepEqual(names("['x] 'v) -> [out] list 'v"), []);

const read = url => readFileSync(url, "utf8");
const sources = new Map();
const chapterText = (lang, name) => read(new URL("./.generated/" + lang + "/" + name + ".md", import.meta.url));

// Every example, including expected output and embedded Yumark, must reach
// the highlighter verbatim. The article program itself precedes the fences.
function checkManuscript(lang, name, html) {
  const source = new URL("./" + lang + "/reference/" + name + ".yu", import.meta.url);
  const program = read(source);
  const rendered = chapterText(lang, name);
  assert.deepEqual(listings(rendered), listings(program), source.pathname);
  // Shiki must paint all three dots in a standalone marker as one token.
  const markers = listings(program).filter(s => /^```yuami(?:-fragment)?\n/.test(s))
    .flatMap(s => s.match(/^\.\.\.$/gm) ?? []);
  if (markers.length) {
    const blocks = html.match(/<div class="language-yuami(?:-fragment)? [^>]*>[\s\S]*?<\/pre>/g) ?? [];
    const painted = blocks.join("").match(/<span class="line"><span [^>]+>\.\.\.<\/span><\/span>/g);
    assert.equal(painted?.length, markers.length, source.pathname);
  }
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
  const byType = lookup(index, "list 'item->opt 'item").declarations;
  for (const name of ["first", "last"]) {
    for (const owner of [undefined, "list"]) {
      const entry = byType.find(row => row.file === "data/list.yu" && row.owner === owner && row.name === name);
      assert.ok(entry?.exact && entry.doc);
      assert.equal(entry.type, "list 'a -> opt 'a");
    }
  }
  assert.ok(!lookup(index, "list 'x -> opt 'y").declarations.some(row => row.file === "data/list.yu"));
  const member = (file, owner, name) => index.declarations.find(row =>
    row.file === file && row.owner === owner && row.name === name);
  const map = member("data/list.yu", "list", "map");
  assert.ok(map.type.includes("Fold(item = ") && map.doc.includes(ja ? "各要素" : "each"));
  assert.ok(member("data/result.yu", "result", "map").type.startsWith("result "));
  assert.equal(member("text/str.yu", "str", "len").type, "str -> int");
  assert.equal(member("text/bytes.yu", "bytes", "len").type, "std::text::bytes::bytes -> int");
  assert.equal(member("time.yu", "clock", "now").type, undefined);
  for (const owner of ["instant", "duration"]) {
    assert.equal(member("time.yu", owner, "eq").type, `std::time::${owner} -> std::time::${owner} -> bool`);
  }
  assert.equal(member("bioc/delayed.yu", "delayed_matrix", "as_delayed").type, "delayed_matrix -> delayed_matrix");
  assert.ok(member("bioc/delayed.yu", "MatrixView", "as_delayed").type.includes("MatrixSource"));
  const method = lookup(index, "std::text::str::str.split_once").declarations[0];
  assert.ok(method.exact && method.owner === "str" && method.type === split.type && method.doc === split.doc);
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

// Crossing the two routers requires a full page load. Check the final
// href and target, including the exact Unicode spelling of the section ID.
function guideLinks(prefix, edition) {
  const links = [];
  for (const [guide, reference] of [
    ["index", "cli"], ["values", "text"], ["values", "functions"], ["effects", "effects"], ["roles", "roles"],
  ]) {
    const page = read(new URL(`../dist${prefix}/guide/${guide}.html`, import.meta.url));
    const target = `${prefix}/reference/${reference}.html#`;
    const link = page.match(/<a [^>]+>/g).find(tag => tag.includes(`href="${target}`));
    assert.ok(link?.includes('target="_self"'), target);
    const id = decodeURIComponent(link.match(/href="[^"]+#([^"]+)"/)[1]);
    const path = reference + ".html#" + id;
    assert.ok(edition.alternate[path], path);
    links.push(path);
    if (guide === "index") continue;
    const back = edition.pages.get(reference + ".html").match(/<a [^>]+>/g)
      .find(tag => tag.includes(`href="${prefix}/guide/${guide}.html#`));
    assert.ok(back?.includes('target="_self"'), reference);
    const section = decodeURIComponent(back.match(/href="[^"]+#([^"]+)"/)[1]);
    assert.ok(page.includes(`id="${section}"`), section);
  }
  return links;
}
assert.deepEqual(guideLinks("", en).map(link => en.alternate[link]), guideLinks("/ja", ja));

// The guide has translated heading IDs. Compare the linked sections by
// position and check the actual destination in the corresponding edition.
function destination(lang, href) {
  if (!/^https:\/\/yuami\.momota\.pw\/(ja\/)?guide\//.test(href)) return href;
  const { pathname, hash } = new URL(href);
  const base = lang === "ja" ? "/ja/guide/" : "/guide/";
  assert.ok(pathname.startsWith(base), href);
  const chapter = pathname.slice(base.length) || "index.html";
  const html = read(new URL("../dist" + base + chapter, import.meta.url));
  if (!hash) return chapter;
  const headings = [...html.matchAll(/<h2 id="([^"]+)"/g)].map(match => match[1]);
  const section = headings.indexOf(decodeURIComponent(hash.slice(1)));
  assert.ok(section >= 0, href);
  return chapter + "#" + section;
}

// Keep the example/output pairs and the destinations of cross-references
// in sync while allowing idiomatic strings and different sentence order.
function structure(lang, name) {
  return chapterText(lang, name.replace(/\.html$/, "")).split(/^## /m).map(section => ({
    fences: section.match(/^```\S+$/gm) || [],
    links: [...section.matchAll(/\]\(([^)]+)\)/g)]
      .map(match => destination(lang, match[1])).sort(),
  }));
}
for (const name of en.pages.keys()) assert.deepEqual(structure("en", name), structure("ja", name), name);
