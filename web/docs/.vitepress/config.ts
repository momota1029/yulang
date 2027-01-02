import { basename, dirname, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { defineConfig, type DefaultTheme, type UserConfigFn } from "vitepress";
import { buildCompiler, linkEditions, renderChapter, renderChapters } from "../../scripts/yumark.mjs";
import yuamiGrammar from "./yulang-grammar";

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

const docs = new URL("../", import.meta.url);
const editions = ["guide/", "ja/guide/"].map(path => ({
  dir: resolve(fileURLToPath(new URL(path, docs))),
  input: new URL(path, docs),
  output: new URL(".generated/" + path, docs),
}));
const renderer = fileURLToPath(new URL("../edition.yu", docs));

function renderGuides(compiler: string) {
  for (const { input, output } of editions) renderChapters(compiler, input, output);
}

const config = defineConfig({
  title: "Yuami",
  description,
  lang: "en",

  base: "/",
  outDir: "../dist-docs",
  appearance: true,
  srcDir: ".generated",

  markdown: {
    languages: [yuamiGrammar],
    config(md) {
      linkEditions(md);
      // Links must also work at /guide/values/ before the client normalizes the URL.
      const open = md.renderer.rules.link_open!;
      md.renderer.rules.link_open = (tokens, i, options, env, self) => {
        const href = tokens[i].attrGet("href");
        if (href?.startsWith("./") && env.relativePath) {
          tokens[i].attrSet("href", "/" + env.relativePath.replace(/[^/]+$/, "") + href.slice(2));
        }
        return open(tokens, i, options, env, self);
      };
    },
  },

  buildEnd({ pages }) {
    const sidebars = { ...englishSidebar, ...japaneseSidebar };
    const expected = Object.values(sidebars).flatMap(groups =>
      groups.flatMap(group => group.items.map(({ link }) => link.slice(1).replace(/\/$/, "/index") + ".md"))
    );
    if (expected.sort().join() !== [...pages].sort().join()) {
      throw new Error("Guide sidebar and manuscripts differ");
    }
  },

  locales: {
    root: {
      label: "English",
      lang: "en",
      title: "Yuami",
      description,
    },
    ja: {
      label: "日本語",
      lang: "ja",
      title: "Yuami",
      description: descriptionJa,
      themeConfig: {
        logoLink: "/ja/guide/",
        nav: [
          { text: "ガイド", link: "/ja/guide/" },
          { text: "リファレンス", link: "/ja/reference/", target: "_self" },
          { text: "仕様", link: "https://github.com/momota1029/yuami/tree/main/spec" },
        ],
        sidebar: japaneseSidebar,
      },
    },
  },

  themeConfig: {
    logoLink: "/guide/",
    nav: [
      { text: "Guide", link: "/guide/" },
      { text: "Reference", link: "/reference/", target: "_self" },
      { text: "Spec (Japanese)", link: "https://github.com/momota1029/yuami/tree/main/spec" },
    ],
    sidebar: englishSidebar,
    socialLinks: [{ icon: "github", link: "https://github.com/momota1029/yuami" }],
    footer: { message: "Yuami" },
  },
});

// VitePress discovers pages before creating the Vite server. Prepare the sources
// first, then let Vite watch the rendered Markdown for hot updates.
const guide: UserConfigFn<DefaultTheme.Config> = ({ command, mode }) => {
  if (command === "serve" && mode === "production") return config; // vitepress preview
  const compiler = buildCompiler();
  renderGuides(compiler);
  return {
    ...config,
    vite: {
      plugins: [{
        name: "yumark-guide",
        configureServer(server) {
          server.watcher.add([...editions.map(({ dir }) => dir), renderer]);
          server.watcher.on("all", (event, file) => {
            const edition = editions.find(({ dir }) => dir === dirname(file));
            try {
              if (file === renderer) renderGuides(compiler);
              else if (edition && file.endsWith(".yu")) {
                const { input, output } = edition;
                if (event === "change") renderChapter(compiler, input, output, basename(file));
                else renderChapters(compiler, input, output);
              }
            } catch (error) {
              server.config.logger.error(String(error));
              server.ws.send({ type: "error", err: { message: String(error), stack: "" } });
            }
          });
        },
      }],
    },
  };
};
export default guide;
