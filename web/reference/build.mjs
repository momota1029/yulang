// Build each edition under its own base so VitePress never overwrites
// the guide's router or the other edition's assets.
import { execFileSync } from "node:child_process";
import { cpSync, mkdirSync, readdirSync, readFileSync, unlinkSync, writeFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { projects } from "./projects.mjs";

const read = url => JSON.parse(readFileSync(url, "utf8"));
const write = (dir, file, data) => writeFileSync(new URL(file, dir), JSON.stringify(data));
const editions = {
  en: new URL("../dist-docs/reference/", import.meta.url),
  ja: new URL("../dist-docs/ja/reference/", import.meta.url),
};

// Keep the same compiler (including its bundled library) for the lookup
// index and both editions' downloadable programs and rendered examples.
const build = execFileSync("cargo", [
  "build", "--locked", "--quiet", "-p", "yu-core", "--features", "syntax", "--bin", "yuami",
  "--message-format=json-render-diagnostics",
], { encoding: "utf8", maxBuffer: 16 * 1024 * 1024 });
const compiler = build.trim().split("\n").map(line => JSON.parse(line))
  .find(row => row.reason === "compiler-artifact" && row.target.name === "yuami" && row.executable);
if (!compiler) throw new Error("Cargo did not report a Yuami executable");
const declarations = JSON.parse(execFileSync(compiler.executable, ["doc", "--std", "--json"],
  { encoding: "utf8", maxBuffer: 16 * 1024 * 1024 }));
const revision = process.env.GITHUB_SHA || "main";

// Key by the exact source comment. An edited comment must never silently
// carry over the translation of an older description.
const translations = read(new URL("./en/comments.json", import.meta.url));
const unused = new Set(Object.keys(translations));
const english = declarations.map(row => {
  if (!Object.hasOwn(translations, row.doc)) return row;
  unused.delete(row.doc);
  return { ...row, doc: translations[row.doc] };
});
if (unused.size) throw new Error("Outdated comment translations in en/comments.json\n" + [...unused].join("\n"));

// Each chapter is a Yuami program. Only its rendered markup goes to
// VitePress, the search index and the downloadable example extractor.
function renderChapters(lang) {
  const input = new URL("./" + lang + "/reference/", import.meta.url);
  const output = new URL("./.generated/" + lang + "/", import.meta.url);
  mkdirSync(output, { recursive: true });
  const pending = new Set(readdirSync(output).filter(name => name.endsWith(".md")));
  for (const name of readdirSync(input).sort()) {
    if (name.endsWith(".md")) throw new Error("Expected a Yumark chapter in " + name);
    if (!name.endsWith(".yu")) continue;
    const file = fileURLToPath(new URL(name, input));
    const body = execFileSync(compiler.executable, ["run", file], {
      encoding: "utf8", timeout: 30000, stdio: ["ignore", "pipe", "inherit"],
    });
    if (!body.startsWith("# ")) throw new Error("Missing chapter title in " + file);
    const page = name.slice(0, -3) + ".md";
    writeFileSync(new URL(page, output), body);
    pending.delete(page);
  }
  for (const old of pending) unlinkSync(new URL(old, output));
  return output;
}

const links = {};
for (const [lang, dir] of Object.entries(editions)) {
  const rendered = renderChapters(lang);
  execFileSync(process.execPath, ["docs/node_modules/vitepress/bin/vitepress.js", "build", "reference"], {
    cwd: new URL("../", import.meta.url),
    env: { ...process.env, YULANG_REFERENCE_LANG: lang },
    stdio: "inherit",
  });
  // Serve exactly the listing shown in each translation, including its final newline.
  const examples = new URL("examples/", dir);
  mkdirSync(examples, { recursive: true });
  for (const [name, file] of Object.entries({ ...projects, cli: "main.yu" })) {
    const source = new URL(name + ".md", rendered);
    const listings = [...readFileSync(source, "utf8").matchAll(/^```yuami-fragment\n([\s\S]*?\n)```$/gm)];
    if (listings.length !== 1) throw new Error("Expected one complete program in " + source.pathname);
    writeFileSync(new URL(file, examples), listings[0][1]);
  }
  execFileSync(compiler.executable, ["doc", "main.yu", "-o", "api.html"], { cwd: examples });
  const path = new URL("topics.json", dir);
  const all = read(path);
  unlinkSync(path);
  links[lang] = all.map(topic => topic.link);
  const topics = all.filter(topic => !topic.link.startsWith("index.html"));
  write(dir, "lookup.json", { topics, declarations: lang === "en" ? english : declarations, revision });
}

// The two editions share the same media files.
cpSync(new URL("./previews/", import.meta.url), new URL("previews/", editions.en), { recursive: true });

// Chapters are sorted by filename, then sections follow document order.
// Each edition uses its own readable fragment IDs.
for (const [lang, dir] of Object.entries(editions)) {
  const other = lang === "en" ? "ja" : "en";
  const alternate = {};
  for (const [i, link] of links[lang].entries()) {
    const target = links[other][i];
    if (link.split("#")[0] !== target?.split("#")[0] || Object.hasOwn(alternate, link)) {
      throw new Error("Unpaired reference section in " + lang + ": " + link);
    }
    alternate[link] = target;
  }
  write(dir, "alternate.json", alternate);
}
