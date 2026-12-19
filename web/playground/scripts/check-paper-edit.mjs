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
        window.projections = 0;
        addEventListener("projected", e => {
            window.localPage = e.detail;
            ++window.projections;
        });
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
    async function centeredDisplay(expectedRows, instant = false) {
        const offsets = await page.evaluate(instant => {
            const frame = instant ? localPage : view;
            const rows = new Map();
            for (const {kind, placement: p} of frame.map.entries) {
                if (kind !== "spelling") continue;
                const key = [p.page, p.row].join("/");
                const row = rows.get(key) || {left: p.left, right: p.right,
                    center: frame.area.left[p.page % 2] + frame.area.width / 2};
                row.left = Math.min(row.left, p.left);
                row.right = Math.max(row.right, p.right);
                rows.set(key, row);
            }
            return [...rows.values()].map(r => (r.left + r.right) / 2 - r.center);
        }, instant);
        assert.equal(offsets.length, expectedRows);
        assert.ok(offsets.every(dx => Math.abs(dx) < .1), "display offsets " + offsets);
    }
    async function typeset(act, draft = false) {
        const n = await page.evaluate(() => paints);
        await act();
        await page.waitForFunction(n => paints > n, n);
        assert.ok(await error.isHidden(), await error.textContent());
        assert.equal(await page.evaluate(() => Boolean(view.draft)), draft);
        assert.equal(await pdf.isEnabled(), !draft);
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

    // The Japanese article puts the front matter and two chapter buffers
    // on the same page. Opening a chapter by its paper site must not
    // transfer its source shift to the surrounding files.
    async function chapterEdit() {
        const initial = await page.evaluate(() => view);
        const chapter = "introduction.yu";
        const hit = initial.map.entries.find(e => e.file === chapter && e.kind === "literal");
        const p = hit.placement;
        await toggle.click();
        const sheet = page.locator('canvas[data-page="' + p.page + '"]');
        const rect = await sheet.boundingBox();
        await sheet.click({position: {
            x: (p.left + (p.right - p.left) * .25) * rect.width / initial.width,
            y: (p.top + p.bottom) / 2 * rect.height / initial.height,
        }});
        assert.equal(await page.locator("#filename").textContent(), chapter);
        assert.ok(await caret.isVisible());
        const intro = await source.inputValue(), phrase = "ここでは、";
        const at = Buffer.from(intro).subarray(0, hit.source.start).toString().length;
        assert.deepEqual(await selection(), [at, at]);
        const n = await page.evaluate(() => projections);
        await typeset(() => page.keyboard.insertText(phrase));
        assert.equal(await source.inputValue(), intro.slice(0, at) + phrase + intro.slice(at));
        assert.ok(await page.evaluate(n => projections > n, n), "a mixed-file sheet must project");
        const {projection, map} = await page.evaluate(() => localPage);
        assert.equal(projection.file, chapter);
        assert.equal(projection.page, p.page);
        assert.equal(projection.ops.map(op => op.Text?.text).join(""), phrase);
        const sites = (m, file) => m.entries.filter(e =>
            e.placement.page === p.page && (e.file || m.file) === file);
        const origin = e => [e.kind, e.source.start, e.source.end];
        for (const file of ["main.yu", "method.yu"]) {
            const before = sites(initial.map, file);
            assert.ok(before.some(e => e.kind === "literal"), file);
            assert.deepEqual(sites(map, file).map(origin), before.map(origin), file);
        }
        await typeset(() => page.keyboard.press("Control+z"));
        assert.equal(await source.inputValue(), intro);
        assert.deepEqual(await page.evaluate(() => view.map), initial.map);
        await toggle.click();
        await page.locator('nav button[title="main.yu"]').click();
        assert.equal(await toggle.getAttribute("aria-pressed"), "false");
        assert.equal(await page.locator("#filename").textContent(), "main.yu");
    }

    if (await page.locator('html:lang(ja) nav button[title="introduction.yu"]').count()) {
        await chapterEdit();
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

    // The original paragraph has no source newline before "も". Move
    // on the shaped rows, retaining the desired x across shorter lines.
    const press = key => page.keyboard.press(key);
    const position = async (at) => assert.deepEqual(await selection(), [at, at]);
    const painted = await page.evaluate(() => paints);
    await press("ArrowDown");
    await position(text.indexOf("も長い文章が続く") + 2);
    await press("ArrowDown");
    await position(text.indexOf("挨拶") + 1);
    await press("ArrowUp");
    await press("ArrowUp");
    await position(start + 1);
    await click("ろにも");
    const edge = text.indexOf("ろにも");
    await press("ArrowDown");
    await position(text.indexOf("。") + 1);
    await press("ArrowUp");
    await position(edge);
    await press("ArrowRight");
    await press("ArrowRight");
    await position(edge + 2);
    await press("ArrowRight");
    await position(edge + 3);
    await press("ArrowLeft");
    await position(edge + 2);
    await press("ArrowLeft");
    await position(edge + 1);
    assert.equal(await page.evaluate(() => paints), painted);
    await click("最初", .75);

    // Chromium dispatches real composition events and maintains its own undo stack.
    const cdp = await page.context().newCDPSession(page);
    // Read the synchronous fallback before the worker can replace it.
    await source.evaluate(el => el.addEventListener("compositionupdate", () => {
        const marker = document.querySelector(".paper-caret");
        const style = getComputedStyle(marker);
        const scale = document.querySelector("canvas").getBoundingClientRect().height / view.height;
        window.immediate = {text: marker.dataset.ime, font: style.fontFamily, size: parseFloat(style.fontSize),
            expected: view.pages[0][0][3] * scale, baseline: parseFloat(style.getPropertyValue("--baseline"))};
    }, {once: true}));
    const preedit = async text => {
        const n = await page.evaluate(() => paints);
        await cdp.send("Input.imeSetComposition", {text, selectionStart: text.length, selectionEnd: text.length});
        await page.waitForFunction(n => paints > n, n);
        assert.ok(await pdf.isDisabled());
        assert.ok(await error.isHidden());
        assert.equal(await caret.getAttribute("data-ime"), null, "the canvas already contains the syllables");
    };
    const proof = () => page.evaluate(() => [view.pages, view.map]);
    const before = await proof();
    await preedit("にゅうりょく");
    const immediate = await page.evaluate(() => window.immediate);
    assert.equal(immediate.text, "にゅうりょく");
    assert.equal(immediate.font, "YuMincho");
    assert.ok(Math.abs(immediate.size - immediate.expected) < .02 && immediate.baseline > 0);
    const long = "入力中の折り返しを確かめる。".repeat(4);
    const projections = await page.evaluate(() => window.projections);
    await preedit(long);
    const shifted = await page.evaluate(() => {
        const y = frame => frame.map.entries.at(-1).placement.top;
        return [window.projections, y(window.localPage), y(view)];
    });
    assert.ok(shifted[0] > projections, "local placement precedes the Wasm response");
    assert.ok(shifted[1] > before[1].entries.at(-1).placement.top, "the following paragraph moves immediately");
    assert.ok(await page.locator(".paper-composing").count() >= 2, "underline across rows");
    assert.ok((await point("後ろ")).row > row);
    await page.evaluate(() => dispatchEvent(new Event("pagehide")));
    assert.equal(await page.evaluate(() =>
        JSON.parse(localStorage.getItem("yumark:draft:1:" + location.pathname)).files["main.yu"]), text);
    await typeset(() => cdp.send("Input.imeSetComposition", {text: "", selectionStart: 0, selectionEnd: 0}));
    assert.deepEqual(await proof(), before, "cancel returns all glyphs and mappings");
    assert.equal(await source.inputValue(), text);
    await preedit("にゅうりょく");
    await preedit("入力");
    const provisional = await proof();
    assert.equal(await page.locator(".paper-composing").count(), 1);
    await typeset(() => cdp.send("Input.insertText", {text: "入力"}));
    assert.deepEqual(await proof(), provisional);
    assert.equal(await page.locator(".paper-composing").count(), 0);
    assert.equal(await source.inputValue(), text.replace("最初", "最入力初"));
    await typeset(() => page.keyboard.press("Control+z"));
    assert.equal(await source.inputValue(), text);
    assert.deepEqual(await proof(), before);

    await click(" " + math, .75);
    await typeset(() => press("ArrowRight"));
    assert.equal(await expanded(), math);
    assert.equal(await page.evaluate(() => view.canonicalReused), true);
    assert.deepEqual(await page.evaluate(() => [view.revealed, view.compile, view.execute]), [true, 0, 0]);
    await typeset(() => click("最初"));
    assert.equal(await expanded(), "");
    assert.equal(await page.evaluate(() => view.canonicalReused), true);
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
    await typeset(() => page.keyboard.type("8"), true);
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
    assert.ok(await pdf.isDisabled(), "an edited command is still literal");
    await source.focus();
    await typeset(() => page.keyboard.press("Escape"));
    assert.equal(await toggle.getAttribute("aria-pressed"), "false");
    assert.equal(await expanded(), "");
    assert.equal((await point("後ろ")).row, row);
    const updated = await exportPDF();
    assert.notDeepEqual(updated, original);

    await click("挨拶");
    await toggle.click();
    await typeset(() => click(command));
    assert.equal(await expanded(), command);
    assert.deepEqual(await page.evaluate(() => [view.revealed, view.compile, view.execute]), [true, 0, 0]);
    await click("こんにちは");
    await preedit("みなさん");
    assert.equal(await expanded(), command.replace("こんにちは", "みなさんこんにちは"));
    await preedit("皆さん、");
    await typeset(() => cdp.send("Input.insertText", {text: "皆さん、"}), true);
    assert.notEqual(await page.evaluate(() => view.canonicalReused), true);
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
    await centeredDisplay(1);
    assert.ok((await point("前文")).row < (await point(block)).row);
    assert.ok((await point(block)).row < (await point("後文")).row);
    assert.deepEqual(await exportPDF(), canonical);
    await typeset(() => click(many));
    assert.equal(await expanded(), many.replaceAll("\n", ""));
    assert.ok((await point("a &= b")).row < (await point("x &= y")).row);
    await centeredDisplay(4);
    await click("x &= y");
    const beforeDisplay = await page.evaluate(() => window.projections);
    await typeset(() => page.keyboard.insertText("2+"), true);
    assert.ok(await page.evaluate(n => window.projections > n, beforeDisplay));
    await centeredDisplay(4, true);
    await centeredDisplay(4);
    assert.equal(await source.inputValue(), displays.replace("x &= y", "2+x &= y"));
    await typeset(() => page.keyboard.press("Control+z"));
    assert.equal(await source.inputValue(), displays);
    await typeset(() => click(single));
    assert.equal(await expanded(), single);
    await typeset(() => click(title));
    assert.equal(await expanded(), title);
    assert.deepEqual(await exportPDF(), canonical);
    for (const token of [numbered, tagged, citation]) {
        await typeset(() => click(token));
        const start = displays.indexOf(token);
        assert.deepEqual(await selection(), [start + 1, start + 1]);
        assert.equal(await expanded(), token.replaceAll("\n", ""));
        if (token !== citation) await centeredDisplay(token.split("\n").length);
        assert.deepEqual(await page.evaluate(() => [view.revealed, view.compile, view.execute]), [true, 0, 0]);
        assert.deepEqual(await exportPDF(), canonical);
    }
    await typeset(() => toggle.click());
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
