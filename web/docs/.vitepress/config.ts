import { defineConfig } from "vitepress";
import yulangGrammar from "./yulang-grammar";

const description =
  "A functional core with algebraic effects, shaped by lightweight scripting syntax.";
const descriptionJa =
  "Algebraic Effects を備えた関数型の核に、LL らしい軽い構文を。";

const englishSidebar = {
  "/guide/": [
    {
      text: "Guide",
      items: [
        { text: "Getting started", link: "/guide/" },
        { text: "Values and functions", link: "/guide/values" },
        { text: "Effects", link: "/guide/effects" },
        { text: "Roles", link: "/guide/roles" },
      ],
    },
  ],
};

const japaneseSidebar = {
  "/ja/guide/": [
    {
      text: "ガイド",
      items: [
        { text: "はじめに", link: "/ja/guide/" },
        { text: "値と関数", link: "/ja/guide/values" },
        { text: "エフェクト", link: "/ja/guide/effects" },
        { text: "role", link: "/ja/guide/roles" },
      ],
    },
  ],
};

export default defineConfig({
  title: "Yulang",
  description,
  lang: "en",

  base: "/",
  outDir: "../dist-docs",
  appearance: true,
  srcExclude: ["README.md", "tools/**"],

  markdown: {
    languages: [yulangGrammar],
  },

  locales: {
    root: {
      label: "English",
      lang: "en",
      title: "Yulang",
      description,
    },
    ja: {
      label: "日本語",
      lang: "ja",
      title: "Yulang",
      description: descriptionJa,
      themeConfig: {
        logoLink: "/ja/guide/",
        nav: [
          { text: "ガイド", link: "/ja/guide/" },
          { text: "仕様", link: "https://github.com/momota1029/yulang/tree/yulang3/spec" },
        ],
        sidebar: japaneseSidebar,
      },
    },
  },

  themeConfig: {
    logoLink: "/guide/",
    nav: [
      { text: "Guide", link: "/guide/" },
      { text: "Spec (Japanese)", link: "https://github.com/momota1029/yulang/tree/yulang3/spec" },
    ],
    sidebar: englishSidebar,
    socialLinks: [{ icon: "github", link: "https://github.com/momota1029/yulang" }],
    footer: { message: "Yulang" },
  },
});
