// Verify the positions that Canvas uses, including after changing a paragraph.
import assert from "node:assert/strict";
import {pathToFileURL} from "node:url";
import {chromium} from "playwright-core";

const browser = await chromium.launch({executablePath: process.env.CHROMIUM});
try {
    const page = await browser.newPage({locale: "ja-JP"});
    page.setDefaultTimeout(18000);
    await page.context().setOffline(true);
    await page.addInitScript(() => {
        window.views = 0;
        addEventListener("painted", e => {
            window.views++;
            window.placements = e.detail.frame.map.entries.map(e => e.placement);
        });
    });
    await page.goto(pathToFileURL(process.argv[2]).href + "?measure");
    await page.waitForFunction(() => window.views > 0);
    const editor = page.locator("#source");
    assert.match(await editor.inputValue(), /成田てみ/);
    const input = [
        "use std::mark::format::*",
        "use std::mark::typeset::*",
        "use std::mark::article::*",
        "use std::mark::theorem::*",
        "use std::mark::amsmath::{*, write_article}",
        "", "write_article manuscript::get()", "", "...", "",
        "左\\hfill()右", "",
        "前\\glue(stretch=500, shrink=100, 250)後", "",
        "文".repeat(40) + "\\glue(shrink=500, 500)後", "",
        "\\proof{" + "語".repeat(37) + "}", "",
        "\\proof{$$dbinom(n,k)=dfrac(1,2)$$}", "",
        "本文 $binom(n,k)$、$tbinom(n,k)$、$tfrac(1,2)$。"
    ].join("\n");
    async function edit(text) {
        const n = await page.evaluate(() => window.views);
        await editor.fill(text);
        await page.waitForFunction(last => window.views > last || !document.querySelector("#error").hidden, n);
        assert.equal(await page.locator("#error").textContent(), "");
        return page.evaluate(() => window.placements);
    }
    const points = await edit(input);
    const para = (i, entries = points) => entries.filter(p => p.paragraph === i);
    const [left, fill, right] = para(0);
    const em = left.right - left.left;
    const near = (x, y) => assert.ok(Math.abs(x - y) < 0.002, x + " vs " + y);
    near(right.right - left.left, 41 * em);
    near(fill.right - fill.left, 39 * em);
    near(para(1)[1].right - para(1)[1].left, 0.75 * em);
    const compressed = para(2);
    assert.equal(compressed[0].row, compressed.at(-1).row);
    near(compressed.at(-1).right, right.right);
    const proof = para(3);
    const mark = proof.at(-1);
    near(mark.right, right.right);
    assert.equal(mark.row, proof[0].row + 1);
    // At least one body character moved to the new line together with the mark.
    assert.equal(proof.at(-3).row, mark.row);
    assert.ok(proof.at(-2).right - proof.at(-2).left >= em - 0.002);
    const displayMark = para(6).at(-1);
    near(displayMark.right, right.right);
    assert.equal(displayMark.row, para(5).at(-1).row + 1);
    const shorter = await edit(input.replace("語".repeat(37), "語".repeat(36)));
    const one = para(3, shorter);
    assert.equal(one[0].row, one.at(-1).row);
    near(one.at(-1).right, right.right);
    console.log("Wasm glue, proof reflow, standalone mark and amsmath OK");
} finally {
    await browser.close();
}
