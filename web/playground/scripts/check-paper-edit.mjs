// CHROMIUM=... node web/playground/scripts/check-paper-edit.mjs target/yumark-preview.html
// A built yumark directory exercises the same surface over local HTTP.
import assert from "node:assert/strict";
import {mkdtemp, readFile, rm, stat} from "node:fs/promises";
import {homedir} from "node:os";
import {join, resolve} from "node:path";
import {pathToFileURL} from "node:url";
import {chromium} from "playwright-core";
import {preview} from "vite";

const math = "$sqrt(3^2+4^2)$", command = '\\hello("こんにちは");';
const text = [
    "use std::mark::format::*", "use std::mark::jlreq::*", "",
    'my hello s = "Say " + s', "write_japanese(manuscript::get())", "", "...", "",
    "最初の行には長い文章が続き、これが十分に長ければ式を開くと改行する " + math + " 後ろにも長い文章が続く。",
    "", "挨拶は " + command + " と書いた。",
].join("\n");
const downloadsPath = await mkdtemp(join(homedir(), "yumark-edit-"));
let browser, server;
try {
    const path = process.argv[2];
    let url = pathToFileURL(path).href;
    if ((await stat(path)).isDirectory()) {
        server = await preview({configFile: false, build: {outDir: resolve(path)},
            preview: {host: "127.0.0.1", port: 0}});
        url = server.resolvedUrls.local[0] + "index.html";
    }
    browser = await chromium.launch({executablePath: process.env.CHROMIUM, downloadsPath});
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
    if (!server) await page.context().setOffline(true);
    await page.goto(url + "?measure");
    await page.waitForFunction(() => window.paints > 0);
    await page.context().setOffline(true);
    const source = page.locator("#source"), toggle = page.locator("#paper-edit");
    const pdf = page.locator("#pdf"), error = page.locator("#error"), caret = page.locator(".paper-caret");
    const selection = () => source.evaluate(e => [e.selectionStart, e.selectionEnd]);
    const expanded = () => page.evaluate(() => {
        const data = new TextEncoder().encode(document.querySelector("#source").value);
        return view.map.entries.filter(e => e.kind === "spelling").map(e =>
            new TextDecoder().decode(data.slice(e.source.start, e.source.end))).join("");
    });
    async function typeset(act, invalid = false) {
        const n = await page.evaluate(() => paints);
        await act();
        await page.waitForFunction(n => paints > n, n);
        assert.equal(await error.isVisible(), invalid, await error.textContent());
        assert.equal(await pdf.isEnabled(), !invalid);
    }
    async function point(token, side = .3) {
        const body = await source.inputValue();
        const at = body.indexOf(token);
        assert.ok(at >= 0, token);
        return page.evaluate(({offset, side}) => {
            const p = view.map.entries.find(e => e.source.start === offset)?.placement;
            if (!p) throw Error("missing placement at " + offset);
            const canvas = document.querySelector('canvas[data-page="' + p.page + '"]').getBoundingClientRect();
            return {x: canvas.width * (p.left + (p.right - p.left) * side) / view.width,
                y: canvas.height * (p.top + p.bottom) / 2 / view.height, row: p.row, page: p.page};
        }, {offset: Buffer.byteLength(body.slice(0, at)), side});
    }
    async function click(token, side) {
        const {x, y, page: sheet} = await point(token, side);
        await page.locator('canvas[data-page="' + sheet + '"]').click({position: {x, y}});
    }
    async function exportPDF() {
        await pdf.click();
        await page.locator("#document[open]").waitFor();
        const hash = await page.evaluate(async () => {
            const bytes = await (await fetch(document.querySelector("#download").href)).arrayBuffer();
            return Array.from(new Uint8Array(await crypto.subtle.digest("SHA-256", bytes)));
        });
        await page.locator("#close").click();
        return hash;
    }

    await typeset(() => source.fill(text));
    const original = await exportPDF(), row = (await point("後ろ")).row;
    assert.equal(await toggle.getAttribute("aria-pressed"), "false");
    await click("最初");
    const start = text.indexOf("最初");
    assert.deepEqual(await selection(), [start, start + 1]);
    assert.equal(await caret.count(), 0);
    await toggle.click();
    await click("最初", .75);
    assert.deepEqual(await selection(), [start + 1, start + 1]);
    assert.ok(await caret.isVisible());

    // Chromium dispatches real composition events and maintains its own undo stack.
    const cdp = await page.context().newCDPSession(page);
    await cdp.send("Input.imeSetComposition", {text: "入力", selectionStart: 2, selectionEnd: 2});
    assert.equal(await caret.getAttribute("data-ime"), "入力");
    assert.ok(await pdf.isDisabled());
    await typeset(() => cdp.send("Input.insertText", {text: "入力"}));
    assert.equal(await source.inputValue(), text.replace("最初", "最入力初"));
    await typeset(() => page.keyboard.press("Control+z"));
    assert.equal(await source.inputValue(), text);

    await typeset(() => click(math));
    assert.equal(await expanded(), math);
    assert.ok((await point("後ろ")).row > row, "the following prose should wrap");
    assert.deepEqual(await exportPDF(), original);
    await click("sqrt");
    await typeset(() => page.keyboard.type("x"), true);
    assert.equal(await expanded(), math.replace("sqrt", "xsqrt"));
    assert.equal(await page.locator("#download").getAttribute("href"), null);
    await typeset(() => page.keyboard.press("Control+z"));
    assert.equal(await expanded(), math);

    await click("3^2");
    await page.keyboard.press("Shift+ArrowRight");
    await page.locator(".paper-range").waitFor();
    await typeset(() => page.keyboard.type("8"));
    const changed = text.replace("3^2", "8^2");
    assert.equal(await source.inputValue(), changed);
    assert.equal(await expanded(), math.replace("3^2", "8^2"));
    await page.waitForFunction(expected =>
        JSON.parse(localStorage.getItem("yumark:draft:1:" + location.pathname) || "{}").files?.["main.yu"] === expected,
        changed);
    const saving = page.waitForEvent("download");
    await page.keyboard.press("Control+s");
    const saved = JSON.parse(await readFile(await (await saving).path(), "utf8"));
    assert.equal(saved.files["main.yu"], changed);
    const updated = await exportPDF();
    assert.notDeepEqual(updated, original);
    await source.focus();
    await typeset(() => page.keyboard.press("Escape"));
    assert.equal(await toggle.getAttribute("aria-pressed"), "false");
    assert.equal(await expanded(), "");
    assert.equal((await point("後ろ")).row, row);
    assert.deepEqual(await exportPDF(), updated);

    await click("挨拶");
    await toggle.click();
    await typeset(() => click(command));
    assert.equal(await expanded(), command);
    await click("こんにちは");
    await typeset(() => page.keyboard.insertText("皆さん、"));
    assert.equal(await expanded(), command.replace("こんにちは", "皆さん、こんにちは"));
    assert.equal(await source.inputValue(), changed.replace("こんにちは", "皆さん、こんにちは"));
    await typeset(() => page.keyboard.press("Control+z"));
    assert.equal(await expanded(), command);
    await typeset(() => click("と書いた"));
    assert.equal(await expanded(), "");
    assert.equal((await selection())[0], changed.indexOf("と書いた"));
    await toggle.click();

    // Displays form paragraphs of their own, even with no surrounding spaces.
    const block = "$$x^2+1$$", single = "$u+2$";
    const many = ["$$", "a &= b \\", "x &= y", "$$"].join("\n");
    const title = "\\title: 題名", numbered = "$$:step\nc=d\n$$";
    const tagged = '$$z=1 \\label("costall")$$';
    const citation = '\\bib("check")';
    const displays = [
        "use std::mark::format::*", "use std::mark::jlreq::*", "use std::mark::typeset::*",
        "use std::mark::article::*", "use std::mark::bibliography::*", "",
        'my books = [entry "check" "確認"]', "write_japanese(manuscript::get())", "", "...", "",
        [title, "前文" + block + "後文", many, single, numbered, tagged, "参考" + citation + "。",
            "\\bibliography(books)"].join("\n\n"),
    ].join("\n");
    await typeset(() => source.fill(displays));
    const canonical = await exportPDF();
    await toggle.click();
    await typeset(() => click(block));
    assert.equal(await expanded(), block);
    assert.ok((await point("前文")).row < (await point(block)).row);
    assert.ok((await point(block)).row < (await point("後文")).row);
    assert.deepEqual(await exportPDF(), canonical);
    await typeset(() => click(many));
    assert.equal(await expanded(), many.replaceAll("\n", ""));
    assert.ok((await point("a &= b")).row < (await point("x &= y")).row);
    await click("x &= y");
    await typeset(() => page.keyboard.insertText("2+"));
    assert.equal(await source.inputValue(), displays.replace("x &= y", "2+x &= y"));
    await typeset(() => page.keyboard.press("Control+z"));
    assert.equal(await source.inputValue(), displays);
    await typeset(() => click(single));
    assert.equal(await expanded(), single);
    await typeset(() => click(title));
    assert.equal(await expanded(), title);
    assert.deepEqual(await exportPDF(), canonical);
    await typeset(() => click(numbered));
    for (const token of [numbered, tagged, citation]) {
        if (token !== numbered) await click(token);
        const start = displays.indexOf(token);
        assert.deepEqual(await selection(), [start, start + token.length]);
        assert.equal(await expanded(), "");
    }
    await toggle.click();
    await typeset(() => page.locator("#language").selectOption("en"));
    assert.equal(await toggle.getAttribute("aria-label"), "Edit on page");
    assert.equal(await toggle.getAttribute("aria-pressed"), "false");
    assert.deepEqual(errors, []);
    console.log("Paper editing: navigation, IME, undo, reflow, PDF, save, diagnostics and language switch OK");
} finally {
    await browser?.close();
    await server?.close();
    await rm(downloadsPath, {recursive: true, force: true});
}
