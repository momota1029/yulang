import assert from "node:assert/strict";
import {execFileSync} from "node:child_process";
import {mkdtempSync, readdirSync, rmSync} from "node:fs";
import {tmpdir} from "node:os";
import {join, resolve} from "node:path";
import {build} from "esbuild";
import {chromium} from "playwright-core";

const bin = resolve(process.argv[2] ?? "target/debug/yuami");
const apps = join(import.meta.dirname, "apps");
const actions = {
  cart: ["minus", "minus", "plus", "plus", "plus", "plus", "plus", "clear", "plus"],
  panels: ["paper", "size", "size", "shipping", "paper", "paper"],
  checklist: ["pack", "inspect", "send", "pack", "send", "inspect"],
  search: [{keyword: "ノート"}, {keyword: "  青  "}, {keyword: "在庫なし"}, "grid", "small", "clear"],
};
assert.deepEqual(readdirSync(apps).filter(f => f.endsWith(".yu")).sort(),
  Object.keys(actions).map(key => key + ".yu").sort());

async function snapshot(page) {
  return page.locator("#screen :is(output,textarea,button)").evaluateAll(nodes =>
    nodes.map(el => [el.tagName, el.dataset.id, el.tagName === "TEXTAREA" ? el.value : el.textContent]));
}

async function interact(page, action) {
  if (typeof action === "string") {
    await page.locator('#screen button[data-id="' + action + '"]').click();
  } else {
    await page.locator('#screen textarea[data-id="keyword"]').fill(action.keyword);
  }
  await page.locator("#screen[aria-busy]").waitFor({state: "detached"});
}

async function check(browser, name, path, bundle) {
  const errors = [];
  const context = await browser.newContext();
  try {
    // Serve both documents from memory or disk without a server or external requests.
    const root = "https://recipes.test/";
    await context.route("**/*", route => {
      const url = route.request().url();
      if (url === root + "react") return route.fulfill({contentType: "text/html", body: '<main id="screen"></main>'});
      if (url === root + "yuami") return route.fulfill({contentType: "text/html", path});
      errors.push(url);
      return route.abort();
    });
    const actual = await context.newPage();
    const reference = await context.newPage();
    for (const page of [actual, reference]) page.on("pageerror", e => errors.push(e.message));
    await actual.goto(root + "yuami");
    await reference.goto(root + "react#" + name);
    await reference.addScriptTag({content: bundle});
    await reference.locator("output").first().waitFor();
    let step = 0;
    for (const action of [null, ...actions[name]]) {
      if (action !== null) {
        await interact(reference, action);
        await interact(actual, action);
      }
      assert.deepEqual(errors, []);
      assert.equal(await actual.locator("[role=alert]").textContent(), "");
      assert.deepEqual(await snapshot(actual), await snapshot(reference), name + " step " + step);
      step++;
    }
    console.log(name + ": " + step + " screens matched");
  } finally {
    await context.close();
  }
}

const {outputFiles} = await build({
  entryPoints: [join(import.meta.dirname, "react.mjs")], bundle: true, write: false,
});
const out = mkdtempSync(join(tmpdir(), "yuami-web-recipes-"));
try {
  for (const name of Object.keys(actions)) {
    const flag = name === "search" ? "--standalone" : "--precompute";
    execFileSync(bin, ["web", flag, join(apps, name + ".yu"), "-o", join(out, name + ".html")],
      {stdio: "inherit"});
  }
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM});
  try {
    for (const name of Object.keys(actions)) {
      await check(browser, name, join(out, name + ".html"), outputFiles[0].text);
    }
  } finally {
    await browser.close();
  }
} finally {
  rmSync(out, {recursive: true, force: true});
}
