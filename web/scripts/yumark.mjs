import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { existsSync, mkdirSync, readdirSync, readFileSync, unlinkSync, writeFileSync } from "node:fs";
import { fileURLToPath } from "node:url";

// Use the workspace compiler and its bundled library, even with a custom Cargo target directory.
export function buildCompiler() {
  const build = execFileSync("cargo", [
    "build", "--locked", "--quiet", "-p", "yu-core", "--features", "syntax", "--bin", "yuami",
    "--message-format=json-render-diagnostics",
  ], { encoding: "utf8", maxBuffer: 16 * 1024 * 1024 });
  const compiler = build.trim().split("\n").map(line => JSON.parse(line))
    .find(row => row.reason === "compiler-artifact" && row.target.name === "yuami" && row.executable);
  if (!compiler) throw new Error("Cargo did not report a Yuami executable");
  return compiler.executable;
}

// Fences in a manuscript, including expected output and nested Yumark examples,
// are literal data. Check them before VitePress applies syntax highlighting.
export const fence = /^```[^\n]*\n[\s\S]*?^```$/gm;
export const listings = text => text.replaceAll("\r\n", "\n").match(fence) || [];

export function renderChapter(compiler, input, output, name) {
  const file = fileURLToPath(new URL(name, input));
  const body = execFileSync(compiler, ["run", file], {
    encoding: "utf8", timeout: 30000, stdio: ["ignore", "pipe", "inherit"],
  });
  if (!body.startsWith("# ")) throw new Error("Missing chapter title in " + file);
  assert.deepEqual(listings(body), listings(readFileSync(file, "utf8")), file);
  const page = name.slice(0, -3) + ".md";
  const target = new URL(page, output);
  if (!existsSync(target) || readFileSync(target, "utf8") !== body) writeFileSync(target, body);
  return page;
}

// Only rendered Markdown enters VitePress. A removed chapter must not survive a later build.
export function renderChapters(compiler, input, output) {
  mkdirSync(output, { recursive: true });
  const pending = new Set(readdirSync(output).filter(name => name.endsWith(".md")));
  for (const name of readdirSync(input).sort()) {
    if (name.endsWith(".md")) throw new Error("Expected a Yumark chapter in " + name);
    if (name.endsWith(".yu")) pending.delete(renderChapter(compiler, input, output, name));
  }
  for (const old of pending) unlinkSync(new URL(old, output));
}

// The guide and reference have separate VitePress routers. Follow links
// between them as ordinary same-tab navigations on the current host.
// VitePress generates heading IDs in decomposed Unicode (e.g. が → か + ゙).
export function linkEditions(md) {
  const open = md.renderer.rules.link_open;
  md.renderer.rules.link_open = (tokens, i, options, env, self) => {
    const token = tokens[i];
    const href = token.attrGet("href");
    if (/^https:\/\/yuami\.momota\.pw\/(ja\/)?(guide|reference)\//.test(href)) {
      const url = new URL(href);
      url.hash = decodeURIComponent(url.hash).normalize("NFD");
      token.attrSet("href", url.pathname + url.search + url.hash);
      token.attrSet("target", "_self");
    }
    return open(tokens, i, options, env, self);
  };
}
