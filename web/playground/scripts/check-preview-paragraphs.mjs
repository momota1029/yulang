// Compare two built Playgrounds using the same Japanese article and viewport.
// Keep the editor and Wasm session alive through one warmup and three pairs.
import assert from "node:assert/strict";
import {resolve} from "node:path";
import {chromium} from "playwright-core";
import {preview} from "vite";

const [before, after] = process.argv.slice(2);
assert.ok(before && after, "expected two Playground dist directories");
const browser = await chromium.launch({executablePath: process.env.CHROMIUM});
const servers = [];
const errors = [];

async function open(path) {
    const server = await preview({build: {outDir: resolve(path)}, preview: {host: "127.0.0.1", port: 0}});
    servers.push(server);
    const page = await browser.newPage({viewport: {width: 1400, height: 920}, locale: "ja-JP"});
    page.on("pageerror", e => errors.push(String(e)));
    await page.addInitScript(() => {
        if (window === parent || !location.pathname.endsWith("/yumark/index.html")) return;
        history.replaceState(null, "", "?measure");
        addEventListener("painted", ({detail: {elapsed, frame}}) => {
            const {compile, execute, layout, reused, count, pages, map} = frame;
            window.result = {times: {compile, execute, layout, elapsed}, reused, count, pages, map};
        });
    });
    await page.goto(server.resolvedUrls.local[0]);
    await page.locator("#mark-tab").click();
    const editor = page.frameLocator("#yumark");
    await editor.locator("#time:not(:empty)").waitFor({state: "attached"});
    await page.context().setOffline(true);
    const input = editor.locator("#source");
    const original = await input.inputValue();
    const middle = original.indexOf("段落の先頭") + 3;
    assert.ok(middle >= 3);
    const first = await input.evaluate(() => window.result);
    assert.equal(first.count, 2);
    const inserts = {plain: [middle, "各々の"], paragraph: [original.trimEnd().length, "\n\nテスト"]};

    async function edit(kind, undo) {
        return input.evaluate((el, {start, text, undo}) => new Promise((resolve, reject) => {
            const timeout = setTimeout(() => reject(Error(document.querySelector("#error").textContent || "timeout")), 10000);
            addEventListener("painted", () => {
                clearTimeout(timeout);
                resolve(window.result);
            }, {once: true});
            el.focus();
            el.setRangeText(undo ? "" : text, start, start + (undo ? text.length : 0), "end");
            el.dispatchEvent(new InputEvent("input", {bubbles: true}));
        }), {start: inserts[kind][0], text: inserts[kind][1], undo});
    }

    return {page, first, edit};
}

function equal(a, b) {
    assert.equal(a.count, b.count);
    assert.deepEqual(a.pages, b.pages);
    assert.deepEqual(a.map, b.map);
}

try {
    const runs = {before: await open(before), after: await open(after)};
    equal(runs.before.first, runs.after.first);
    const samples = [];
    for (let i = 0; i < 4; ++i) {
        const pair = {};
        for (const name of i % 2 ? ["after", "before"] : ["before", "after"]) {
            const run = runs[name];
            await run.page.bringToFront();
            pair[name] = {};
            for (const kind of i % 2 ? ["paragraph", "plain"] : ["plain", "paragraph"]) {
                const result = await run.edit(kind, false);
                const restored = await run.edit(kind, true);
                assert.equal(result.reused, name === "after" || kind === "plain");
                assert.equal(restored.reused, result.reused);
                assert.notDeepEqual(result.pages, run.first.pages);
                equal(restored, run.first);
                pair[name][kind] = result;
                if (i) samples.push({i, name, kind, ...result.times, undo: restored.times.elapsed});
            }
        }
        for (const kind of ["plain", "paragraph"]) equal(pair.before[kind], pair.after[kind]);
    }
    assert.deepEqual(errors, []);
    console.log(JSON.stringify({browser: browser.version(), samples}, (_, x) =>
        typeof x === "number" ? Math.round(x * 10) / 10 : x, 2));
} finally {
    await browser.close();
    for (const server of servers) await server.close();
}
