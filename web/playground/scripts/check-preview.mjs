// Run against a local HTML file or loopback build. --measure opts into one warmup and three
// paired samples in the same page. No server-side rendering is available.
import { chromium } from "playwright-core";
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";

const url = new URL(process.argv[2] ?? "http://127.0.0.1:8765/");
const local = url.protocol === "file:";
if (!local) assert.equal(url.hostname, "127.0.0.1");
url.searchParams.set("measure", "");
const browser = await chromium.launch({executablePath: process.env.CHROMIUM});
try {
    const page = await browser.newPage({viewport: {width: 1360, height: 940}, locale: "ja-JP"});
    const errors = [], requests = [];
    page.on("pageerror", e => errors.push(String(e)));
    page.on("request", request => requests.push(request.url()));
    page.setDefaultTimeout(15000);
    await page.addInitScript(() => {
        window.framesSeen = 0;
        window.submitted = 0;
        window.Worker = class extends Worker {
            postMessage(message, ...args) {
                if (message?.files) window.submitted++;
                return super.postMessage(message, ...args);
            }
            constructor(...args) {
                super(...args);
                this.addEventListener("message", ({data}) => {
                    if (!data.frame || data.scroll) return;
                    window.patch = data.base === undefined ? null : {
                        commands: data.frame.pages.reduce((n, p) => n + p.items.length, 0),
                        entries: data.frame.entries.items.length,
                    };
                });
            }
        };
        addEventListener("painted", e => {
            window.shown = e.detail;
            window.framesSeen++;
        });
    });
    if (local) await page.context().setOffline(true);
    await page.goto(url.href);
    await page.waitForFunction(() => window.shown || !document.querySelector("#error").hidden);
    assert.equal(await page.locator("#error").textContent(), "");
    assert.equal(await page.locator("canvas").count(), 2);
    assert.ok(requests.every(s => local ? /^(file|blob):/.test(s) : s.startsWith(url.origin + "/")));
    const original = await page.evaluate(() => window.shown.frame);
    // The number of placements stays the same. The named panels add
    // origins for each caption character and one nested body call each.
    assert.equal(new Set(original.map.entries.map(e => JSON.stringify(e.placement))).size, 1272);
    assert.equal(original.map.entries.length, 1631 + 14 + 16 + 2);
    if (process.env.YUMARK_MAP) {
        assert.deepEqual(original.map, JSON.parse(await readFile(process.env.YUMARK_MAP, "utf8")));
    }
    // After initial loading, no edit needs a network connection.
    await page.context().setOffline(true);
    const source = page.locator("#source");
    const tab = name => page.locator('nav button[title="' + name + '.yu"]');
    const next = () => page.evaluate(() => window.framesSeen);
    const wait = async n => {
        await page.waitForFunction(last => window.framesSeen > last || !document.querySelector("#error").hidden, n);
        assert.equal(await page.locator("#error").isVisible(), false, await page.locator("#error").textContent());
    };
    const edit = async (src, reset = false) => {
        await page.evaluate(force => document.body.toggleAttribute("data-reset", force), reset);
        const before = await next();
        await source.fill(src);
        await wait(before);
        return page.evaluate(() => window.shown);
    };
    const hit = original.map.entries.find(e => e.file === "introduction.yu" && e.kind === "literal");
    const first = page.locator("canvas").first();
    const box = await first.boundingBox();
    const p = hit.placement;
    await first.click({position: {
        x: (p.left + p.right) / 2 * box.width / original.width,
        y: (p.top + p.bottom) / 2 * box.height / original.height,
    }});
    assert.equal(await page.locator("#filename").innerText(), "introduction.yu");
    const selected = await source.evaluate(e => e.value.slice(e.selectionStart,e.selectionEnd));
    const utf8 = Buffer.from(await source.inputValue());
    assert.equal(selected, utf8.subarray(hit.source.start, hit.source.end).toString());
    await tab("method").click();
    const a = await source.inputValue(), b = a.replace("1^2+", "1^3+");
    assert.notEqual(a, b);
    const bytes = Buffer.from(a);
    const sites = original.map.entries.filter(e => e.file === "method.yu");
    const spelling = e => bytes.subarray(e.source.start, e.source.end).toString();
    for (const [command, body, characters, placements] of [
        ["\\table:scores", "\\score_rows()", 14, 20],
        ["\\figure:pages", "\\diagram()", 16, 22],
    ]) {
        const outer = sites.filter(e => e.kind === "embedding" && spelling(e).startsWith(command + "["));
        assert.equal(outer.length, placements);
        const {start, end} = outer[0].source;
        const inside = sites.filter(e => start < e.source.start && e.source.end < end);
        const title = inside.filter(e => e.kind === "literal").map(spelling);
        assert.equal(title.length, characters);
        assert.deepEqual(inside.filter(e => e.kind === "embedding").map(spelling), [body]);
        assert.equal(spelling(outer[0]), command + "[" + title.join("") + "]{" + body + "}");
    }
    // Where the proof and its literal overlap, a click selects the literal.
    const start = bytes.indexOf("空きは合計");
    assert.ok(start > 0);
    const text = original.map.entries.find(e => e.file === "method.yu" &&
        e.kind === "literal" && e.source.start === start);
    const cell = text.placement;
    assert.ok(original.map.entries.some(e => e.file === "method.yu" && e.kind === "embedding" &&
        e.placement.paragraph === cell.paragraph && e.placement.bytes.start === cell.bytes.start &&
        bytes.subarray(e.source.start, e.source.end).toString().startsWith("\\proof(")));
    await first.click({position: {
        x: (cell.left + cell.right) / 2 * box.width / original.width,
        y: (cell.top + cell.bottom) / 2 * box.height / original.height,
    }});
    assert.equal(await source.evaluate(e => e.value.slice(e.selectionStart, e.selectionEnd)), "空");
    const baseline = await first.evaluate(c => c.toDataURL());
    const sent = await page.evaluate(() => window.submitted);
    const answer = await edit(b);
    assert.equal(await page.evaluate(() => window.submitted), sent + 1);
    assert.equal(answer.frame.reused, true);
    const patch = await page.evaluate(() => window.patch);
    assert.ok(patch.commands > 0 && patch.commands < answer.frame.pages[0].length);
    assert.equal(patch.entries, 0);
    assert.equal(answer.frame.paragraphs, 37);
    const editedPixels = await first.evaluate(c => c.toDataURL());
    assert.notEqual(editedPixels, baseline);
    // Resizing discards the bitmap, forcing a full redraw at both scales.
    await page.locator("#plus").click();
    const zoomed = await first.evaluate(c => c.toDataURL());
    await edit(a);
    await edit(b);
    assert.equal(await first.evaluate(c => c.toDataURL()), zoomed);
    await page.locator("#fit").click();
    assert.equal(await first.evaluate(c => c.toDataURL()), editedPixels);
    const fresh = await edit(b, true);
    assert.equal(fresh.frame.reused, false);
    assert.equal(await page.evaluate(() => window.patch), null);
    assert.deepEqual(answer.frame.pages, fresh.frame.pages);
    assert.deepEqual(answer.frame.map, fresh.frame.map);
    // A comment moves the UTF-8 ranges without changing any pixels.
    const annotated = b.replace("...\n", "...\n// 組版用メモ\n");
    assert.notEqual(annotated, b);
    const moved = await edit(annotated);
    assert.deepEqual(moved.frame.pages, fresh.frame.pages);
    assert.notDeepEqual(moved.frame.map, fresh.frame.map);
    const positions = await page.evaluate(() => window.patch);
    assert.equal(positions.commands, 0);
    assert.ok(positions.entries > 0);
    const rebuilt = await edit(annotated, true);
    assert.deepEqual(moved.frame.map, rebuilt.frame.map);
    const previousFrames = await next();
    const beforeComposition = await page.evaluate(() => window.submitted);
    await source.evaluate(async (el, text) => {
        document.body.removeAttribute("data-reset");
        el.dispatchEvent(new CompositionEvent("compositionstart"));
        el.value = text + "入力中";
        el.dispatchEvent(new Event("input"));
        await new Promise(resolve => setTimeout(resolve, 0));
        el.dispatchEvent(new CompositionEvent("compositionend"));
        el.value = text;
        el.dispatchEvent(new Event("input"));
    }, b);
    await wait(previousFrames);
    assert.equal(await page.evaluate(() => window.submitted), beforeComposition + 1);
    assert.deepEqual(await page.evaluate(() => window.shown.frame.map), answer.frame.map);
    const previous = await first.evaluate(c => c.toDataURL());
    await source.fill(b + "\n\\unknown;");
    await page.locator("#error").waitFor({state:"visible"});
    assert.match(await page.locator("#error").innerText(), /method.yu.*unknown/);
    assert.equal(await first.evaluate(c => c.toDataURL()), previous);
    await source.fill(a);
    await page.locator("#error").waitFor({state:"hidden"});
    await page.waitForFunction(() => document.querySelector("#time").textContent.length > 0);
    // An ordinary paragraph adds no new dictionary requirement. A
    // heading at the same position changes declarations and must relink.
    const prose = a.replace("#:verify", "追加した本文。\n\n#:verify");
    const appended = await edit(prose);
    assert.equal(appended.frame.reused, true);
    assert.notDeepEqual(appended.frame.pages, original.pages);
    const restored = await edit(a);
    assert.equal(restored.frame.reused, true);
    assert.deepEqual(restored.frame.pages, original.pages);
    assert.deepEqual(restored.frame.map, original.map);
    const added = a.replace("#:verify", "#:new 節の追加\n追加した本文。\n\n#:verify");
    const changed = await edit(added);
    assert.equal(changed.frame.reused, false);
    const full = await edit(added, true);
    assert.deepEqual(changed.frame.pages, full.frame.pages);
    assert.deepEqual(changed.frame.map, full.frame.map);
    // A formula literal temporarily adds shaped text to the font arguments.
    // Returning to a plain formula must see the original table again.
    const literal = a.replace("1^2+2^2+2^2=9", '"合計" = 9');
    assert.notEqual(literal, a);
    const shaped = await edit(literal);
    assert.notDeepEqual(shaped.frame.pages, original.pages);
    const shapedFull = await edit(literal, true);
    assert.deepEqual(shaped.frame.pages, shapedFull.frame.pages);
    assert.deepEqual(shaped.frame.map, shapedFull.frame.map);
    const plain = await edit(a);
    assert.deepEqual(plain.frame.pages, original.pages);
    assert.deepEqual(plain.frame.map, original.map);
    assert.equal(await first.evaluate(c => c.toDataURL()), baseline);
    // Start a fresh compilation and change the manuscript while it
    // is running. Only the final edit should reach the displayed frame.
    const previousCount = await next();
    await page.evaluate(async ([intermediate, latest]) => {
        document.body.setAttribute("data-reset", "");
        const input = document.querySelector("#source");
        const replace = text => {
            input.value = text;
            input.dispatchEvent(new Event("input"));
        };
        replace(intermediate);
        await new Promise(resolve => setTimeout(resolve, 0));
        if (document.querySelector("#run").textContent !== "停止") throw Error("expected a pending build");
        document.body.removeAttribute("data-reset");
        replace(latest);
    }, [added, b]);
    await wait(previousCount);
    assert.deepEqual(await page.evaluate(() => window.shown.frame.pages), answer.frame.pages);
    await edit(a);
    // Zooming and going back to the fitted width use the current frame.
    const count = await next();
    await page.locator("#plus").click();
    assert.ok((await first.boundingBox()).width > box.width);
    await page.locator("#fit").click();
    assert.equal((await first.boundingBox()).width, box.width);
    assert.equal(await next(), count);
    assert.deepEqual(errors, []);
    console.log(browser.version(), "formula patch", patch, "position patch", positions,
        "offline edits, maps, recovery, source jumps, superseded builds and zoom OK");
    if (process.argv.includes("--measure")) {
        const samples = {full: [], incremental: []};
        for (let i = 0; i < 4; i++) {
            for (const reset of i % 2 ? [false, true] : [true, false]) {
                const {elapsed, frame} = await edit(b, reset);
                assert.equal(frame.reused, !reset);
                assert.deepEqual(frame.pages, answer.frame.pages);
                assert.deepEqual(frame.map, answer.frame.map);
                const {compile,execute,layout} = frame;
                if (i) samples[reset ? "full" : "incremental"].push({compile,execute,layout,elapsed});
                await edit(a);
            }
        }
        console.log(JSON.stringify(samples));
    }
} finally {
    await browser.close();
}
