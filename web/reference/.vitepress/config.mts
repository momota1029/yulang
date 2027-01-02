import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { linkEditions } from "../../scripts/yumark.mjs";
import { tutorials } from "../projects.mjs";
import yuami from "../../docs/.vitepress/yulang-grammar";

const ja = process.env.YULANG_REFERENCE_LANG === "ja";
const lang = ja ? "ja" : "en";
const base = ja ? "/ja/reference/" : "/reference/";
const sections = new Map();
const chapters = [
  [ja ? "使い方" : "Getting started", ["index", "cli"]],
  [ja ? "作品集と入門" : "Gallery and tutorials", ["gallery", ...Object.keys(tutorials)]],
  [ja ? "作りたいものから探す" : "Projects", ["documents", "games", "sprites", "music", "video"]],
  [ja ? "言語" : "Language", ["syntax", "functions", "operators", "types", "control", "modules", "roles", "effects"]],
  [ja ? "データ分析" : "Data analysis", ["numeric", "dataframes", "matrices"]],
  [ja ? "標準ライブラリ" : "Standard library", ["collections", "errors", "text", "parsers", "library"]],
];
const srcDir = ".generated/" + lang;
const source = (file) => readFileSync(new URL("../" + srcDir + "/" + file, import.meta.url), "utf8");

export default {
  title: "Yuami",
  description: ja
    ? "Yuamiの構文、標準ライブラリの宣言、実行例と出力を目的や記号から調べる。"
    : "Look up Yuami syntax and standard library declarations by task, symbol, or name. Run examples and compare their output.",
  lang,
  head: [["link", { rel: "icon", href: "data:," }]],
  base,
  srcDir,
  outDir: "../dist-docs" + base,
  markdown: {
    languages: [yuami],
    headers: { level: [2] },
    // The site also serves <chapter>.html at <chapter>/index.html.
    // Root sibling links at the reference base for both URLs.
    config(md) {
      linkEditions(md);
      const normalize = md.normalizeLink;
      md.normalizeLink = href => normalize(href.replace(/^\.\/(?=[\w-]+\.md)/, "/"));
    },
  },
  themeConfig: {
    nav: [
      { text: ja ? "リファレンス" : "Reference", link: "/" },
      { text: ja ? "ガイド" : "Guide", link: ja ? "https://yuami.momota.pw/ja/guide/" : "https://yuami.momota.pw/guide/", target: "_self", noIcon: true },
      { text: ja ? "仕様" : "Spec (Japanese)", link: "https://github.com/momota1029/yuami/tree/main/spec" },
      { component: "ReferenceLanguage" },
    ],
    outline: { label: ja ? "このページの項目" : "On this page" },
    docFooter: { prev: ja ? "前の項目" : "Previous", next: ja ? "次の項目" : "Next" },
    sidebarMenuLabel: ja ? "目次" : "Contents",
    returnToTopLabel: ja ? "先頭へ" : "Back to top",
    sidebar: chapters.map(([text, pages]) => ({
      text,
      items: pages.map((name) => ({
        text: name === "index" ? (ja ? "目的と記号から探す" : "Tasks and symbols") : source(name + ".md").split("\n")[0].slice(2),
        link: name === "index" ? "/" : "/" + name,
      })),
    })),
  },
  transformHead({ pageData: { relativePath } }) {
    if (!relativePath.endsWith(".md")) return [];
    const path = relativePath === "index.md" ? "" : relativePath.replace(/\.md$/, ".html");
    return ["en", "ja"].map(hreflang => [
      "link", { rel: "alternate", hreflang,
        href: "https://yuami.momota.pw" + (hreflang === "ja" ? "/ja" : "") + "/reference/" + path },
    ]);
  },
  // Keep VitePress's actual fragment IDs, including headings with punctuation.
  transformPageData({ relativePath, title, headers }) {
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
    const files = chapters.flatMap(([, names]) => names.map(name => name + ".md")).sort();
    if (files.join() !== [...pages].sort().join()) throw new Error("Reference sidebar and files differ");
    const topics = files.flatMap(file => {
      if (!sections.has(file)) throw new Error("Missing reference page " + file);
      return sections.get(file);
    });
    writeFileSync(join(outDir, "topics.json"), JSON.stringify(topics));
  },
};
