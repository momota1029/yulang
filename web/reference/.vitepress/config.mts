import { execFileSync } from "node:child_process";
import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import yulang from "../../docs/.vitepress/yulang-grammar";

const sections = new Map();
const chapters = [
  ["使い方", ["index", "cli"]],
  ["言語", ["syntax", "functions", "operators", "types", "control", "modules", "roles", "effects"]],
  ["標準ライブラリ", ["collections", "errors", "text", "parsers", "numeric", "library"]],
];
const source = (file) => readFileSync(new URL("../ja/reference/" + file, import.meta.url), "utf8");

export default {
  title: "Yulang",
  description: "Yulangの構文、標準ライブラリの宣言、実行例と出力を目的や記号から調べる。",
  lang: "ja",
  head: [["link", { rel: "icon", href: "data:," }]],
  base: "/ja/reference/",
  srcDir: "ja/reference",
  outDir: "../dist-docs/ja/reference",
  markdown: {
    languages: [yulang],
    headers: { level: [2] },
    // The site also serves <chapter>.html at <chapter>/index.html.
    // Root sibling links at the reference base for both URLs.
    config(md) {
      const normalize = md.normalizeLink;
      md.normalizeLink = href => normalize(href.replace(/^\.\/(?=[\w-]+\.md)/, "/"));
    },
  },
  themeConfig: {
    nav: [
      { text: "リファレンス", link: "/" },
      { text: "ガイド", link: "https://yulang.momota.pw/ja/guide/" },
      { text: "仕様", link: "https://github.com/momota1029/yulang/tree/main/spec" },
    ],
    outline: { label: "このページの項目" },
    docFooter: { prev: "前の項目", next: "次の項目" },
    sidebarMenuLabel: "目次",
    returnToTopLabel: "先頭へ",
    sidebar: chapters.map(([text, pages]) => ({
      text,
      items: pages.map((name) => ({
        text: name === "index" ? "目的と記号から探す" : source(name + ".md").split("\n")[0].slice(2),
        link: name === "index" ? "/" : "/" + name,
      })),
    })),
  },
  // Keep VitePress's actual fragment IDs, including headings with punctuation.
  transformPageData({ relativePath, title, headers }) {
    if (relativePath === "index.md") return;
    const [intro, ...parts] = source(relativePath).split(/^## /m);
    if (!parts.length || parts.length !== headers.length) {
      throw new Error("Cannot match reference sections in " + relativePath);
    }
    const page = relativePath.replace(/\.md$/, ".html");
    sections.set(relativePath, [
      { title, heading: title, body: intro, link: page },
      ...headers.map(({ title: heading, slug }, index) => ({
        title, heading, body: parts[index].replace(/\]\([^)]+\)/g, "]"),
        link: page + "#" + slug,
      })),
    ]);
  },
  buildEnd({ outDir, pages }) {
    const topics = pages.filter(file => file !== "index.md").sort().flatMap(file => {
      if (!sections.has(file)) throw new Error("Missing reference page " + file);
      return sections.get(file);
    });
    const declarations = JSON.parse(execFileSync("cargo", [
      "run", "--locked", "--quiet", "-p", "yu-syntax", "--example", "reference_index",
    ], { encoding: "utf8", maxBuffer: 16 * 1024 * 1024 }));
    const revision = process.env.GITHUB_SHA || "main";
    writeFileSync(join(outDir, "lookup.json"), JSON.stringify({ topics, declarations, revision }));
  },
};
