// Compare two offline builds in isolated browser contexts. The candidate
// always has an article prepared by Wizer, the baseline optionally does.
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {pathToFileURL} from "node:url";
import {chromium} from "playwright-core";

const [candidate, baseline, ...options] = process.argv.slice(2);
const bothPrepared = options.includes("--both-prepared");
const editing = options.includes("--edit");
assert.ok(candidate && baseline, "expected candidate and baseline HTML paths");
const article = {};
for (const name of ["main", "introduction", "method", "conclusion", "experiment"]) {
    const file = name + ".yu";
    article[file] = readFileSync(new URL("../../../examples/yumark_article/" + file, import.meta.url),
        "utf8").replace(/\r\n?/g, "\n");
}
const browser = await chromium.launch({executablePath: process.env.CHROMIUM});

async function open(html, files, reuse) {
    const page = await browser.newPage({viewport: {width: 940, height: 780}, locale: "ja-JP"});
    try {
        const errors = [];
        page.on("pageerror", e => errors.push(String(e)));
        page.setDefaultTimeout(20000);
        await page.context().setOffline(true);
        await page.addInitScript(files => {
            if (files) localStorage.setItem("yumark:draft:1:" + location.pathname,
                JSON.stringify({format: "yumark", version: 1, active: "main.yu", files}));
            addEventListener("painted", ({detail: {frame}}) => {
                const {compile, execute, layout, reused, pages, map, count} = frame;
                window.first = {times: {navigation: performance.now(), compile, execute, layout},
                    reused, pages, map, count};
            }, {once: true});
        }, files);
        await page.goto(pathToFileURL(html).href + "?measure");
        await page.waitForFunction(() => window.first || !document.querySelector("#error").hidden);
        assert.deepEqual(errors, []);
        const error = await page.locator("#error").textContent();
        if (reuse === null) {
            assert.match(error, /experiment.yu/);
            assert.equal(await page.locator("canvas").count(), 0);
            await page.locator('nav button[title="experiment.yu"]').click();
            await page.locator("#source").fill(article["experiment.yu"]);
            await page.waitForFunction(() => window.first);
            assert.ok(await page.locator("#error").isHidden());
            reuse = bothPrepared || html === candidate;
        } else {
            assert.equal(error, "");
        }
        const result = await page.evaluate(() => window.first);
        assert.equal(result.reused, reuse);
        assert.equal(result.count, 2);
        assert.equal(result.pages.length, 2);
        if (editing) {
            await page.locator('nav button[title="method.yu"]').click();
            const edits = [];
            for (let n = 0; n < 3; n++) {
                const edited = await page.locator("#source").evaluate((el, n) => {
                    const views = new WeakMap();
                    const record = e => views.set(e.detail, performance.now() - start);
                    addEventListener("view", record);
                    const painted = new Promise(resolve => addEventListener("painted", e => {
                        removeEventListener("view", record);
                        const {elapsed, frame} = e.detail;
                        const drawn = views.get(frame);
                        const {compile, execute, layout, reused, pages, map} = frame;
                        resolve({times: {elapsed, drawn, compile, execute, layout}, reused, pages, map});
                    }, {once: true}));
                    const text = n % 2 ? el.value.replace("1^3+", "1^2+") : el.value.replace("1^2+", "1^3+");
                    if (text === el.value) throw Error("formula missing");
                    el.value = text;
                    const start = performance.now();
                    el.dispatchEvent(new Event("input"));
                    return painted;
                }, n);
                assert.ok(edited.reused);
                assert.ok(edited.times.drawn > 0);
                if (n % 2) assert.deepEqual(edited.pages, result.pages);
                else assert.notDeepEqual(edited.pages, result.pages);
                assert.deepEqual(errors, []);
                edits.push(edited);
            }
            return {times: edits.map(e => e.times), pages: edits.map(e => e.pages), map: edits.map(e => e.map)};
        }
        assert.deepEqual(errors, []);
        return {...result, error};
    } finally {
        await page.context().close();
    }
}

async function pair(files, reuse, reverse) {
    const outcomes = {};
    for (const key of reverse ? ["after", "before"] : ["before", "after"]) {
        outcomes[key] = await open(key === "before" ? baseline : candidate, files,
            key === "before" && !bothPrepared && reuse !== null ? false : reuse);
    }
    const {before, after} = outcomes;
    assert.deepEqual(after.error, before.error);
    assert.deepEqual(after.pages, before.pages);
    assert.deepEqual(after.map, before.map);
    return {before: before.times, after: after.times};
}

try {
    if (options.includes("--measure") || editing) {
        const samples = [];
        const pairs = options.includes("--five") ? 5 : 3;
        for (let i = 0; i <= pairs; i++) {
            const sample = await pair(null, true, i % 2);
            if (i) samples.push(sample);
        }
        console.log(JSON.stringify(samples));
    } else {
        await pair(null, true);
        const edited = {...article,
            "introduction.yu": article["introduction.yu"].replace("六行目", "第六行目"),
            "method.yu": article["method.yu"].replace("1^2+", "1^3+")};
        for (const file of ["introduction.yu", "method.yu"]) assert.notEqual(edited[file], article[file]);
        await pair(edited, true);
        await pair({...edited, "experiment.yu": article["experiment.yu"] + "\nmy extra = 42\n"}, false);
        await pair({...edited, "experiment.yu": article["experiment.yu"] + '\nmy invalid:int = "文字"\n'}, null);
        console.log(browser.version(), "starter, edited draft, module change and diagnostic match");
    }
} finally {
    await browser.close();
}
