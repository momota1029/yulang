// Compare two offline starts with the same source. Then compare the same
// chapter edit with and without the Wasm session, keeping fonts resident.
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {pathToFileURL} from "node:url";
import {isDeepStrictEqual} from "node:util";
import {chromium} from "playwright-core";

const [packages, article, option] = process.argv.slice(2);
assert.ok(option === undefined || option === "--compare-edits", "unknown comparison mode");
assert.ok(packages && article, "expected two preview HTML paths");
const files = {"introduction.yu": "", "conclusion.yu": "", "experiment.yu": ""};
for (const name of ["main.yu", "method.yu"]) {
    files[name] = readFileSync(new URL("../../../examples/yumark_packages/" + name, import.meta.url),
        "utf8").replace(/\r\n?/g, "\n");
}
const original = files["method.yu"];
const edited = original.replace("sqrt(3^2+4^2)", "sqrt(4^2+3^2)");
assert.notEqual(original, edited);

function equal(a, b) {
    assert.ok(isDeepStrictEqual(a.pages, b.pages), "different paper");
    assert.ok(isDeepStrictEqual(a.map, b.map), "different source map");
}

const browser = await chromium.launch({executablePath: process.env.CHROMIUM});

async function open(prepared, path = prepared ? packages : article) {
    const page = await browser.newPage({viewport: {width: 940, height: 780}, locale: "ja-JP"});
    const errors = [];
    page.on("pageerror", e => errors.push(String(e)));
    await page.context().setOffline(true);
    await page.addInitScript(files => {
        if (files) localStorage.setItem("yumark:draft:1:" + location.pathname,
            JSON.stringify({format: "yumark", version: 1, active: "main.yu", files}));
        let drawn;
        window.start = 0;
        addEventListener("view", () => drawn = performance.now() - window.start);
        addEventListener("painted", ({detail: {frame, elapsed}}) => {
            const {compile, execute, layout, reused, count, pages, map} = frame;
            if (!window.start) elapsed = performance.now();
            window.result = {times: {compile, execute, layout, drawn, elapsed}, reused, count, pages, map};
        });
    }, prepared ? null : files);
    await page.goto(pathToFileURL(path).href + "?measure");

    async function read() {
        await page.waitForFunction(() => window.result || !document.querySelector("#error").hidden);
        assert.deepEqual(errors, []);
        assert.equal(await page.locator("#error").textContent(), "");
        const result = await page.evaluate(() => window.result);
        assert.equal(result.count, 2);
        assert.equal(result.pages.length, 2);
        assert.ok(result.map.entries.some(e => e.file === "method.yu"));
        return result;
    }

    async function edit(text, reset) {
        await page.locator("#source").evaluate((el, {text, reset}) => {
            if (el.value === text) throw Error("expected an edit");
            window.result = null;
            document.body.toggleAttribute("data-reset", reset);
            el.value = text;
            window.start = performance.now();
            el.dispatchEvent(new Event("input"));
        }, {text, reset});
        const result = await read();
        assert.equal(result.reused, !reset);
        return result;
    }

    const first = await read();
    assert.equal(first.reused, prepared);
    assert.equal(await page.locator("#source").inputValue(), files["main.yu"]);
    await page.locator('nav button[title="method.yu"]').click();
    assert.equal(await page.locator("#source").inputValue(), original);
    return {first, edit, close: () => page.context().close()};
}

async function edits({first, edit}) {
    const samples = [];
    for (let i = 0; i <= 3; i++) {
        const pair = {};
        let previous;
        for (const reset of i % 2 ? [true, false] : [false, true]) {
            const result = await edit(edited, reset);
            assert.ok(!isDeepStrictEqual(first.pages, result.pages));
            if (previous) equal(previous, result);
            previous = result;
            pair[reset ? "full" : "incremental"] = result.times;
            equal(first, await edit(original, false));
        }
        if (i) samples.push(pair);
    }
    return samples;
}

// With --compare-edits the two paths are prepared package builds of the
// same manuscript. Keep both workers and their fonts alive for all pairs.
async function compareEdits() {
    const before = await open(true, article);
    const after = await open(true, packages);
    equal(before.first, after.first);
    const samples = [];
    let reference;
    for (let i = 0; i <= 3; i++) {
        const pair = {};
        for (const run of i % 2 ? [after, before] : [before, after]) {
            const changed = await run.edit(edited, false);
            const restored = await run.edit(original, false);
            assert.ok(!isDeepStrictEqual(changed.pages, run.first.pages));
            reference ??= changed;
            equal(reference, changed);
            equal(run.first, restored);
            pair[run === after ? "after" : "before"] = [changed.times, restored.times];
        }
        if (i) samples.push(pair);
    }
    equal(reference, await after.edit(edited, true));
    equal(after.first, await after.edit(original, true));
    return {samples};
}

async function compareStartup() {
    const startup = [];
    for (let i = 0; i <= 3; i++) {
        const pair = {};
        let previous;
        for (const prepared of i % 2 ? [true, false] : [false, true]) {
            const run = await open(prepared);
            if (previous) equal(previous, run.first);
            previous = run.first;
            pair[prepared ? "prepared" : "draft"] = run.first.times;
            await run.close();
        }
        if (i) startup.push(pair);
    }
    const run = await open(true);
    const samples = await edits(run);
    return {startup, edits: samples};
}

try {
    const results = option === "--compare-edits" ? await compareEdits() : await compareStartup();
    console.log(JSON.stringify({browser: browser.version(), ...results}));
} finally {
    await browser.close();
}
