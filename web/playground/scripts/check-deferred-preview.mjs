// Exercise the actual offline worker and compare page commands and hit areas.
import assert from "node:assert/strict";
import {readFile} from "node:fs/promises";
import {pathToFileURL} from "node:url";
import {chromium} from "playwright-core";

const sample = await readFile(new URL("../../../examples/yumark_defer/main.yu", import.meta.url), "utf8");
const browser = await chromium.launch({executablePath: process.env.CHROMIUM});
try {
    const page = await browser.newPage({viewport: {width: 1050, height: 960}});
    page.setDefaultTimeout(30000);
    await page.context().setOffline(true);
    const errors = [];
    page.on("pageerror", e => errors.push(String(e)));
    await page.addInitScript(() => {
        window.builds = 0;
        addEventListener("painted", ({detail: {frame}}) => {
            window.builds++;
            window.paper = {pages: frame.pages, map: frame.map};
        });
    });
    await page.goto(pathToFileURL(process.argv[2]).href + "?measure");
    const result = async n => {
        await page.waitForFunction(n => window.builds > n || !document.querySelector("#error").hidden, n);
        assert.equal(await page.locator("#error").isVisible(), false, await page.locator("#error").textContent());
        return page.evaluate(() => window.paper);
    };
    await result(0);
    const source = page.locator("#source");
    async function edit(text, reset = false) {
        const last = await page.evaluate(reset => {
            document.body.toggleAttribute("data-reset", reset);
            return window.builds;
        }, reset);
        await source.fill(text);
        await page.waitForFunction(n => window.builds > n, last);
        return result(last);
    }
    const first = await edit(sample);
    assert.equal(first.pages.length, 1);
    const change = sample.replace('width("甲")', 'width("甲甲")');
    const updated = await edit(change);
    assert.notDeepEqual(updated.pages, first.pages);
    assert.deepEqual(await edit(sample, true), first);
    assert.deepEqual(await edit(change, true), updated);
    const start = sample.split("my cite_odd")[0] + [
        "my grid = a4 {lines:2,} 8 1",
        "my base = body_style grid 0",
        "my setup_grid = with_style (page_setup {area:measure_grid grid,} (stock grid {})) base",
        "output_with_defaults (manuscript::get()) base article_block (just setup_grid)",
        "...", "",
    ].join("\n");
    const cycle = start + 'あいうえお\\defer(\\() -> if layout::pages() == 1: "かきくけこ" else: "八")\n\nさしすせそ';
    const stable = cycle.replace('"八"', '"かきくけこ"');
    const prev = await edit(stable);
    assert.equal(prev.pages.length, 2);
    const screenshot = () => page.locator("canvas").first().evaluate(c => c.toDataURL());
    const before = await screenshot();
    await source.fill(cycle);
    const error = page.locator("#error");
    await error.waitFor({state: "visible"});
    const message = await error.textContent();
    for (const text of ["period 2", "layout::pages() = 1", "layout::pages() = 2", "かきくけこ", "八"]) {
        assert.ok(message.includes(text), message);
    }
    assert.equal(await screenshot(), before);
    assert.deepEqual(await edit(stable), prev);
    assert.deepEqual(await edit(sample), first);
    // A child owns the declaration. Its use in the parent precedes the
    // embed, and the parent's deferred box also reads its own local name.
    const example = file => readFile(new URL("../../../examples/yumark_references/" + file, import.meta.url), "utf8");
    const tab = name => page.locator('nav button[title="' + name + '.yu"]');
    await tab("method").click();
    const chapter = await example("method.yu");
    await edit(chapter);
    await tab("main").click();
    const named = await edit(await example("main.yu"));
    await tab("method").click();
    const revised = chapter.replace("整数の二倍", "どの整数の二倍も");
    const changed = await edit(revised);
    assert.notDeepEqual(changed.pages, named.pages);
    assert.deepEqual(await edit(chapter, true), named);
    assert.deepEqual(await edit(revised, true), changed);
    await page.evaluate(() => document.body.removeAttribute("data-reset"));
    await source.fill(revised.replaceAll("double", "renamed"));
    await error.waitFor({state: "visible"});
    assert.match(await error.textContent(), /double/);
    assert.deepEqual(await edit(chapter), named);
    assert.deepEqual(errors, []);
    console.log("Offline deferred text, chapter references, fresh vs edited pages and map, oscillation and recovery OK");
} finally {
    await browser.close();
}
