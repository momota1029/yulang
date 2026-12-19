// CHROMIUM=... node web/playground/scripts/check-slides.mjs target/yumark-preview.html
import assert from "node:assert/strict";
import {readFile} from "node:fs/promises";
import {pathToFileURL} from "node:url";
import {chromium} from "playwright-core";

const deck = await readFile(new URL("../../../examples/yumark_steps/main.yu", import.meta.url), "utf8");
const browser = await chromium.launch({executablePath: process.env.CHROMIUM});
try {
    const page = await browser.newPage({viewport: {width: 1440, height: 930}, locale: "ja-JP"});
    const errors = [];
    page.on("pageerror", err => errors.push(String(err)));
    page.setDefaultTimeout(20000);
    await page.addInitScript(() => {
        window.paints = window.builds = 0;
        window.Worker = class extends Worker {
            postMessage(message, ...args) {
                if (message?.files) ++window.builds;
                return super.postMessage(message, ...args);
            }
        };
        addEventListener("projected", e => {
            window.edits?.push({paint: window.paints, frame: e.detail});
        });
        addEventListener("painted", e => {
            window.elapsed = e.detail.elapsed;
            window.proof = e.detail.frame;
            ++window.paints;
        });
    });
    const target = process.argv[2];
    const url = target.startsWith("http://") ? target : pathToFileURL(target).href;
    if (url.startsWith("file:")) await page.context().setOffline(true);
    await page.goto(url + "?measure");
    await page.waitForFunction(() => window.paints);
    await page.context().setOffline(true);
    const source = page.locator("#source"), original = await source.inputValue();
    const next = page.locator("#slide-next"), back = page.locator("#slide-prev");
    const buttons = page.locator("#slide-list button");
    async function load(text) {
        const n = await page.evaluate(() => paints);
        await source.fill(text);
        await page.waitForFunction(n => paints > n || !document.querySelector("#error").hidden, n);
        assert.equal(await page.locator("#error").isVisible(), false, await page.locator("#error").textContent());
    }
    async function visible(index, slide, step) {
        const sheet = page.locator("#paper canvas:not([hidden])");
        await page.locator('#paper canvas[data-page="' + index + '"]:not([hidden])').waitFor();
        assert.equal(await sheet.count(), 1);
        assert.equal(await page.locator("#slide-index").textContent(), "スライド " + slide + " / 2");
        assert.equal(await page.locator("#slide-step").textContent(), "段階 " + step);
        assert.equal(await buttons.nth(slide - 1).getAttribute("aria-current"), "true");
    }
    // The hidden drawing already reserves its rectangle at step one.
    // At step two the drawing stays fixed as the next paragraph moves.
    async function reflow(index) {
        await source.evaluate(e => {
            const at = e.value.indexOf("校庭に");
            e.focus();
            e.setSelectionRange(at, at);
        });
        await page.locator(".paper-caret").waitFor();
        const {before, n} = await page.evaluate(() => {
            window.edits = [];
            return {before: proof, n: paints};
        });
        const panel = before.area.panels.find(p => p.page === 1);
        assert.ok(panel.wrap);
        assert.equal(before.area.panels.some(p => p.page === index), index === 1);
        const a = "友人と二人で", b = "声をかけ合いながら";
        const edited = deck.replace("校庭に", a + b + "校庭に");
        await page.keyboard.insertText(a);
        await page.keyboard.insertText(b);
        const drafts = await page.evaluate(() => {
            const saved = window.edits;
            delete window.edits;
            return saved;
        });
        const ink = d => d.frame.projection.ops.map(op => op.Text?.text).join("");
        assert.ok(drafts.some(d => ink(d) === a), "the first insertion gets its own projection");
        const last = drafts.at(-1);
        assert.equal(last.paint, n, "both insertions project before the next proof");
        assert.equal(ink(last), a + b);
        assert.ok(drafts.every(d => d.frame.projection.page === index));

        const site = (frame, text, token, step = index) => {
            const start = Buffer.byteLength(text.slice(0, text.indexOf(token)));
            return frame.map.entries.find(e => e.placement.page === step && e.source.start === start)?.placement;
        };
        const close = (x, y) => assert.ok(Math.abs(x - y) < .1, x + " vs " + y);
        function check(frame) {
            const beside = frame.map.entries.filter(e => e.kind === "literal" && e.placement.page === index &&
                e.placement.bottom > panel.y && e.placement.top < panel.y + panel.height);
            assert.ok(beside.length && beside.every(e => e.placement.right <= panel.x + .1));
            close(site(frame, edited, "だろう。").top, site(before, deck, "だろう。").top + before.area.leading);
            const figure = site(frame, edited, "\\shadow()");
            const following = site(frame, edited, "地面に");
            if (index === 0) {
                assert.equal(figure, undefined);
                assert.equal(following, undefined);
            } else {
                const fixed = site(before, deck, "\\shadow()");
                close(figure.left, fixed.left);
                close(figure.top, fixed.top);
                close(following.top, site(before, deck, "地面に").top + before.area.leading);
            }
        }
        check(last.frame);
        // Other steps receive the source shift but keep their original pixels.
        close(site(last.frame, edited, "だろう。", 2).top, site(before, deck, "だろう。", 2).top);
        await page.waitForFunction(n => paints > n, n);
        check(await page.evaluate(() => proof));
        await visible(index, 1, (index + 1) + " / 3");
        const count = await page.evaluate(() => paints);
        await page.keyboard.press("Control+z");
        if (await source.inputValue() !== deck) await page.keyboard.press("Control+z");
        assert.equal(await source.inputValue(), deck);
        await page.waitForFunction(count => paints > count, count);
        assert.deepEqual(await page.evaluate(() => proof.map), before.map);
        await visible(index, 1, (index + 1) + " / 3");
    }

    const bundled = original === deck;
    if (bundled) assert.equal(await page.evaluate(() => proof.reused), true);
    else {
        assert.equal(await next.isVisible(), false);
        await load(deck);
    }
    await visible(0, 1, "1 / 3");
    assert.deepEqual(await page.evaluate(() => proof.slides), [
        {title: "影を使って木の高さを測る", first: 0, end: 3},
        {title: "測る時刻が違うとき", first: 3, end: 4},
    ]);
    assert.ok(await back.isDisabled());
    await page.locator("#paper-edit").click();
    await reflow(0);
    await next.click();
    await reflow(1);
    await back.click();
    await page.locator("#paper-edit").click();
    await page.locator("#slide-toggle").click();
    assert.equal(await buttons.count(), 2);
    const before = await page.evaluate(() => {
        window.initialSheets = [...document.querySelectorAll("#paper canvas")];
        return paints;
    });
    await next.click();
    await visible(1, 1, "2 / 3");
    if (process.env.YUMARK_SHOT) await page.screenshot({path: process.env.YUMARK_SHOT});
    await next.click();
    await visible(2, 1, "3 / 3");
    assert.equal(await page.evaluate(() => paints), before);
    assert.ok(await page.evaluate(() => initialSheets.length === 3 &&
        initialSheets.every(c => c.isConnected)));
    await page.locator("#paper-edit").click();
    await source.evaluate(e => e.setSelectionRange(e.value.indexOf("と分かる"), e.value.indexOf("と分かる")));
    await page.locator(".paper-caret").waitFor();
    await back.click();
    await visible(1, 1, "2 / 3");
    assert.equal(await page.locator(".paper-caret").count(), 0);
    await page.locator("#paper-edit").click();
    await load(deck.replace("同じ時刻", "同じ時間"));
    assert.equal(await page.evaluate(() => proof.reused), true);
    await visible(1, 1, "2 / 3");
    const builds = await page.evaluate(() => window.builds);
    await buttons.last().click();
    await visible(3, 2, "1 / 1");
    assert.ok(await next.isDisabled());
    await back.click();
    await visible(2, 1, "3 / 3");
    await next.click();
    await visible(3, 2, "1 / 1");
    await buttons.first().click();
    await visible(0, 1, "1 / 3");
    assert.equal(await page.evaluate(() => window.builds), builds);
    await buttons.first().press("Escape");
    assert.equal(await buttons.first().isVisible(), false);
    // Cross a group boundary, then remove the active step while it is displayed.
    await load(deck.replace("と分かる。", "と分かる。\n\n\\pause()\n\n確かめよう。"));
    for (let i = 0; i < 3; ++i) await next.click();
    await visible(3, 1, "4 / 4");
    await load(deck);
    await visible(2, 1, "3 / 3");
    if (process.argv.includes("--measure")) {
        const result = {rebuild: [], edit: []};
        let first;
        for (let i = 0; i < 4; ++i) {
            for (const reset of i % 2 ? [false, true] : [true, false]) {
                await page.evaluate(on => document.body.toggleAttribute("data-reset", on), reset);
                await load(deck.replace("同じ時刻", "同じ時間"));
                const sample = await page.evaluate(() => ({elapsed, proof}));
                assert.equal(sample.proof.reused, !reset);
                first ??= sample.proof;
                assert.deepEqual(sample.proof.map, first.map);
                assert.deepEqual(sample.proof.pages, first.pages);
                if (i) result[reset ? "rebuild" : "edit"].push(sample.elapsed);
                await page.evaluate(() => document.body.removeAttribute("data-reset"));
                await load(deck);
            }
        }
        console.log(browser.version(), JSON.stringify(result));
    }
    if (bundled) {
        await page.locator("#theme").selectOption("dark");
        await page.locator("#language").selectOption("en");
        await page.waitForFunction(() => document.querySelector("#slide-index").textContent === "Slide 1 / 2");
        await page.setViewportSize({width: 390, height: 844});
        await page.locator("#slide-toggle").click();
        assert.equal(await buttons.first().locator("span").textContent(), "How tall is the tree?");
        assert.ok(await page.locator("#slide-bar").evaluate(e => e.scrollWidth <= e.clientWidth));
        await next.click();
        assert.equal(await page.locator("#slide-step").textContent(), "Step 2 / 3");
        await page.locator("#pdf").click();
        await page.locator("#document[open]").waitFor();
        assert.equal(await page.locator("#pdf-pages").textContent(), "4 pages");
    } else {
        await load(original);
        assert.equal(await next.isVisible(), false);
        assert.equal(await page.locator("#paper canvas[hidden]").count(), 0);
    }
    assert.deepEqual(errors, []);
    console.log("Slide navigation, incremental edit, cursor, group boundary and return to article OK");
} finally {
    await browser.close();
}
