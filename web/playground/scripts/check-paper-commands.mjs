// CHROMIUM=... node web/playground/scripts/check-paper-commands.mjs target/yumark-preview.html
import assert from "node:assert/strict";
import {pathToFileURL} from "node:url";
import {chromium} from "playwright-core";

const heading = "#:area 面積を求める", equation = "$$:step\nA=(a b)/2\n$$";
const reference = "\\ref:step;", inner = "$$2 A=a b$$", diagram = "\\diagram()";
const text = [
    "use std::mark::format::*", "use std::mark::typeset::*",
    "use std::mark::ams::theorem::*", "use std::mark::article::*", "",
    "my diagram() =",
    "    my shape = sketch 8500 3800 60 [(100,3600,100,100),(100,100,8300,3600),(8300,3600,100,3600)]",
    '    figure "triangle" "三角形の面積" shape', "",
    "write_article manuscript::get()", "", "...", "",
    heading, "直角三角形の面積を求めよう。", "",
    equation, "",
    "\\proof{式" + reference + "の右辺は長方形の面積の半分になる。", "",
    inner, "", "よって求める面積が分かる。}", "",
    diagram, "", "最後に辺の長さを確認する。",
].join("\n");

const browser = await chromium.launch({executablePath: process.env.CHROMIUM});
try {
    const page = await browser.newPage({viewport: {width: 1360, height: 940}, locale: "ja-JP"});
    const errors = [];
    page.on("pageerror", err => errors.push(String(err)));
    page.setDefaultTimeout(20000);
    await page.addInitScript(() => {
        window.paints = 0;
        addEventListener("painted", e => {
            window.view = e.detail.frame;
            ++window.paints;
        });
    });
    const target = process.argv[2];
    const url = target.startsWith("http://") ? target : pathToFileURL(target).href;
    if (url.startsWith("file:")) await page.context().setOffline(true);
    await page.goto(url + "?measure");
    await page.waitForFunction(() => window.paints > 0);
    await page.context().setOffline(true);
    const source = page.locator("#source"), toggle = page.locator("#paper-edit");
    const error = page.locator("#error"), pdf = page.locator("#pdf");
    const press = key => page.keyboard.press(key);
    async function paint(action, draft = false) {
        const n = await page.evaluate(() => paints);
        await action();
        await page.waitForFunction(n => paints > n || !document.querySelector("#error").hidden, n);
        assert.ok(await error.isHidden(), await error.textContent());
        assert.equal(await page.evaluate(() => Boolean(view.draft)), draft);
        assert.equal(await pdf.isEnabled(), !draft);
    }
    async function click(token, side = .3) {
        const at = text.indexOf(token);
        assert.ok(at >= 0, token);
        const {sheet, x, y} = await page.evaluate(({offset, side}) => {
            const p = view.map.entries.find(e => e.source.start === offset).placement;
            const box = document.querySelector('canvas[data-page="' + p.page + '"]').getBoundingClientRect();
            return {sheet: p.page, x: (p.left + (p.right - p.left) * side) * box.width / view.width,
                y: (p.top + p.bottom) / 2 * box.height / view.height};
        }, {offset: Buffer.byteLength(text.slice(0, at)), side});
        await page.locator('canvas[data-page="' + sheet + '"]').click({position: {x, y}});
    }
    async function opened(token) {
        const actual = await page.evaluate(() => {
            const raw = new TextEncoder().encode(document.querySelector("#source").value);
            return view.map.entries.filter(e => e.kind === "spelling").map(e =>
                new TextDecoder().decode(raw.slice(e.source.start, e.source.end))).join("");
        });
        assert.equal(actual, token.replaceAll("\n", ""));
        assert.deepEqual(await page.evaluate(() => [view.revealed, view.compile, view.execute]), [true, 0, 0], token);
        const [a, b] = await source.evaluate(e => [e.selectionStart, e.selectionEnd]);
        const start = text.indexOf(token);
        assert.ok(a === b && start <= a && a <= start + token.length, token);
        assert.ok(await page.locator(".paper-caret").isVisible());
    }

    await paint(() => source.fill(text));
    const original = await page.evaluate(() => view.map);
    await toggle.click();
    // The proof heading covers all of its contents in the source map.
    // Its argument must not swallow the reference or the inner display.
    for (const token of [heading, equation, reference, inner, diagram]) {
        await paint(() => click(token));
        await opened(token);
        await paint(() => click("最後に"));
    }
    // Approach the same nested reference from the literal on either side.
    for (const [near, side, key] of [["式" + reference, .8, "ArrowRight"], ["の右辺", .2, "ArrowLeft"]]) {
        await click(near, side);
        await paint(() => press(key));
        await opened(reference);
        await paint(() => click("最後に"));
    }

    // Backspace at the right edge reveals the command without deleting
    // the entire sketch. Only the next key removes the closing parenthesis.
    await source.evaluate((e, n) => e.setSelectionRange(n, n), text.indexOf(diagram) + diagram.length);
    await paint(() => press("Backspace"));
    assert.equal(await source.inputValue(), text);
    await opened(diagram);
    await paint(() => press("Backspace"), true);
    const broken = diagram.slice(0, -1);
    assert.equal(await source.inputValue(), text.replace(diagram, broken));
    await opened(broken);
    await press("Escape");
    await error.waitFor();
    assert.ok(await pdf.isDisabled());
    await paint(() => press("Control+z"));
    assert.equal(await source.inputValue(), text);
    assert.deepEqual(await page.evaluate(() => view.map), original);
    assert.deepEqual(errors, []);
    console.log("Paper command clicks, nested arrows, draft deletion, diagnostics and undo OK");
} finally {
    await browser.close();
}
