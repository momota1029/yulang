// Test the production build. Nothing specific to composition is fetched
// by the code tab, and switching modes must not throw away either editor.
import assert from "node:assert/strict";
import {existsSync, readFileSync} from "node:fs";
import {checkCommandFix, checkInspection} from "./check-inspection.mjs";
import {chromium} from "playwright-core";
import {preview} from "vite";

const {default: roman, script} = await import("../dist/yumark/roman-fonts.js");
const fontCount = 3 + roman.length + (script ? 1 : 0);
assert.ok(script === null || script === "STIXTwoMath-Regular");
assert.ok(roman.length === 0 || roman.length === 5);
for (const file of ["STIXTwoMath-Regular.otf", "STIXTwoMath-OFL.txt"]) {
    assert.equal(existsSync(new URL("../dist/yumark/" + file, import.meta.url)), !!script);
}
const server = await preview({preview: {host:"127.0.0.1", port:0}});
let browser;
try {
    browser = await chromium.launch({executablePath: process.env.CHROMIUM});
    const page = await browser.newPage({viewport:{width:1400,height:920}, locale:"ja-JP"});
    const errors = [], requests = [];
    page.on("pageerror", e => errors.push(String(e)));
    page.on("request", req => requests.push(req.url()));
    page.setDefaultTimeout(20000);
    await page.goto(server.resolvedUrls.local[0]);
    await page.waitForFunction(() => document.getElementById("result").textContent.startsWith("25"));
    if (process.env.CAPTURE) await page.screenshot({path:process.env.CAPTURE+"/code.png"});
    const mark = page.locator("#mark-tab"), code = page.locator("#code-tab");
    const input = page.locator("#source");
    const color = node => node.first().evaluate(e => getComputedStyle(e).color);
    const keyword = await color(page.locator("#editor-highlight .tok-keyword"));
    await input.fill('say "手元の入力"');
    assert.equal(await page.locator("h1 [role=tab]").count(), 2);
    const left = await code.boundingBox(), right = await mark.boundingBox();
    assert.equal(left.y, right.y);
    assert.ok(right.x >= left.x + left.width);
    const typography = node => node.evaluate(e => {
        const css = getComputedStyle(e);
        return [css.fontFamily, css.fontSize, css.lineHeight, css.tabSize, css.padding, css.caretColor];
    });
    await code.focus();
    await code.press("ArrowRight");
    assert.ok(await mark.evaluate(e => e === document.activeElement));
    assert.ok(!requests.some(url => url.includes("/yumark/") || url.endsWith(".otf")));
    await mark.press("Enter");
    const preview = page.frameLocator("#yumark");
    await preview.locator("#pdf:enabled").waitFor();
    assert.equal(requests.filter(url => url.endsWith(".otf")).length, fontCount);
    assert.ok(requests.some(url => url.endsWith("/latinmodern-math.otf")));
    assert.equal(requests.some(url => url.endsWith("/STIXTwoMath-Regular.otf")), !!script);
    assert.equal(requests.filter(url => url.endsWith("yumark_preview_bg.wasm")).length,1);
    assert.equal(requests.filter(url => url.endsWith("yumark_editor_wasm_bg.wasm")).length,1);
    if (process.env.CAPTURE) await page.screenshot({path:process.env.CAPTURE+"/mark.png"});
    assert.ok(await preview.locator("header").isHidden());
    assert.deepEqual(await preview.locator("nav button").allTextContents(),
        ["main.yu", "introduction.yu", "method.yu", "conclusion.yu", "experiment.yu"]);
    const src = preview.locator("#source");
    assert.deepEqual(await typography(src), await typography(input));
    assert.equal(await color(preview.locator("#mirror .keyword")), keyword);
    const selected = preview.locator("nav [aria-pressed=true]");
    async function checkSelectedTab() {
        await selected.hover();
        assert.ok(await selected.evaluate(e => {
            const css = getComputedStyle(e);
            return css.color !== css.backgroundColor;
        }));
    }
    await checkSelectedTab();
    // Reproduce a user font override on form controls only. Check the
    // pointer hit in the textarea at the far end of a highlighted line.
    const override = await src.evaluateHandle(e => {
        const style = document.createElement("style");
        style.textContent = "textarea { font-family: serif !important; letter-spacing: 2px !important; }";
        document.head.append(style);
        e.focus();
        return style;
    });
    const point = await preview.locator("#mirror").evaluate(e => {
        const token = Array.from(e.querySelectorAll("span")).find(t => t.textContent === "format");
        const r = token.getBoundingClientRect(), box = e.getBoundingClientRect();
        return {x: r.left - box.left + 1, y: (r.top + r.bottom)/2 - box.top};
    });
    await src.click({position:point});
    assert.equal(await src.evaluate(e => e.selectionStart), (await src.inputValue()).indexOf("format"));
    await override.evaluate(s => s.remove());
    await src.blur();
    await src.focus();
    await selected.press("ArrowDown");
    assert.equal(await selected.textContent(), "main.yu");
    await preview.locator("nav button:focus").press("Enter");
    assert.equal(await selected.textContent(), "introduction.yu");
    assert.ok(await src.evaluate(e => e === document.activeElement));
    await preview.locator('nav button[title="main.yu"]').click();
    const width = (await src.boundingBox()).width;
    await preview.locator("#toggle-files").click();
    assert.ok(await preview.locator("nav").isHidden());
    assert.ok((await src.boundingBox()).width > width);
    await preview.locator("#toggle-files").click();
    assert.equal((await src.boundingBox()).width, width);
    // Inspect a partial member inside a real command in the parent document.
    const before = await src.inputValue();
    // Inspect the first mirror update in the same task as the input.
    // A fenced example is local code. Math in prose has no reference sigils.
    const sample = before + "\n\n$x$\n\n```yuami\nmy $合計 = 1\n&合計 = $合計 + 1\n```\n";
    const instant = await src.evaluate(async (input, text) => {
        const mirror = input.ownerDocument.getElementById("mirror");
        const painted = new Promise(resolve => {
            const watch = new MutationObserver(() => {
                watch.disconnect();
                resolve([mirror.textContent, ...Array.from(mirror.querySelectorAll(".sigil"), s => s.textContent)]);
            });
            watch.observe(mirror, {childList:true});
        });
        input.value = text;
        input.dispatchEvent(new Event("input", {bubbles:true}));
        return painted;
    }, sample);
    assert.deepEqual(instant, [sample+"\n", "$", "&", "$"]);
    await preview.locator("#mirror .regexp").filter({hasText:"x"}).first().waitFor();
    assert.deepEqual(await preview.locator("#mirror .sigil").allTextContents(), ["$", "&", "$"]);
    const partial = before + '\n\n和🦋\\bib("check".tr';
    await src.fill(partial + ")");
    await src.evaluate((e,at) => e.setSelectionRange(at,at), partial.length);
    await src.press("Control+Space");
    const trim = preview.locator('#names button[value="trim"]');
    await trim.waitFor();
    assert.equal(await trim.locator("small").textContent(), "str");
    await src.press("Enter");
    assert.equal(await src.inputValue(), partial + "im)");
    await src.fill(before);
    await preview.locator("#pdf:enabled").waitFor();
    await checkInspection(preview);
    const edited = (await src.inputValue()).replace("選択", "検討") + "\n\n地の文の my と use";
    await src.fill(edited);
    await preview.locator("#mirror .keyword").filter({hasText:"use"}).first().waitFor();
    assert.equal(await preview.locator("#mirror").textContent(), edited + "\n");
    assert.equal(await preview.locator("#mirror .keyword").filter({hasText:"my"}).count(), 0);
    async function exportPDF() {
        await preview.locator("#pdf:enabled").click();
        const dialog = preview.locator("#document[open]");
        await dialog.waitFor();
        assert.ok(await dialog.evaluate(d => d.scrollWidth <= d.clientWidth));
        const link = dialog.locator("#download");
        const transfer = page.waitForEvent("download");
        await link.click();
        assert.equal((await transfer).suggestedFilename(), "manuscript.pdf");
        await dialog.locator("#close").click();
        await dialog.waitFor({state:"hidden"});
    }
    await exportPDF();
    await code.click();
    assert.equal(await input.inputValue(),'say "手元の入力"');
    await mark.click();
    assert.equal(await src.inputValue(),edited);
    assert.equal(requests.filter(url => url.endsWith("yumark_preview_bg.wasm")).length,1);
    assert.equal(requests.filter(url => url.endsWith("yumark_editor_wasm_bg.wasm")).length,1);
    // Theme changes must keep the canvas, PDF and current draft. Language
    // changes have independent sources and must never reuse the other PDF.
    const lang = value => page.locator('[data-language-choice="' + value + '"]').click();
    const theme = async value => {
        await page.locator('[data-theme-choice="' + value + '"]').click();
        await preview.locator('html[data-resolved-theme="' + value + '"]').waitFor();
    };
    const canvas = preview.locator("#paper canvas").first();
    await canvas.evaluate(c => window.originalCanvas = c);
    await theme("dark");
    await checkSelectedTab();
    assert.deepEqual(await typography(src), await typography(input));
    assert.ok(await canvas.evaluate(c => c === window.originalCanvas &&
        getComputedStyle(c).colorScheme === "light" &&
        c.getContext("2d").getImageData(0,0,1,1).data.every(x => x === 255)));
    assert.equal(await src.inputValue(), edited);
    await lang("en");
    await preview.locator('html[lang="en"] #pdf:enabled').waitFor();
    assert.equal(await preview.locator("#state").textContent(), "Ready");
    // The current amsart compositor fits this example, including its
    // references, on two letter pages (verified against native --flow).
    assert.equal(await preview.locator("#count").textContent(), "2 pages");
    assert.match(await src.inputValue(), /use std::mark::ams::\*/);
    assert.match(await src.inputValue(), /\\author: Temi Narita/);
    assert.match(await src.inputValue(), /\n\n\.\.\.\n\n\\title: Where should a page end\?/);
    assert.equal(await preview.locator("#download").getAttribute("href"), null);
    await exportPDF();
    const englishPDF = await preview.locator("#download").getAttribute("href");
    await theme("light");
    assert.ok(englishPDF && englishPDF === await preview.locator("#download").getAttribute("href"));
    await page.emulateMedia({colorScheme: "dark"});
    await page.locator('[data-theme-choice="system"]').click();
    await preview.locator('html[data-resolved-theme="dark"]').waitFor();
    if (process.env.CAPTURE) await page.screenshot({path:process.env.CAPTURE+"/english-dark.png"});
    await page.emulateMedia({colorScheme: "light"});
    await preview.locator('html[data-resolved-theme="light"]').waitFor();
    const tab = name => preview.locator('nav button[title="' + name + '.yu"]').click();
    await tab("method");
    const method = await src.inputValue();
    assert.match(method, /Measuring empty space/);
    await src.fill(method + "\n\n\\unknown()");
    await preview.locator("#error button").waitFor();
    assert.match(await preview.locator("#error").textContent(), /method\.yu, line \d+.*Unknown name/);
    assert.ok(await preview.locator("#pdf").isDisabled());
    const enEdit = method + "\n\nAn English note.";
    await src.fill(enEdit);
    await lang("ja");
    await preview.locator('html[lang="ja"] #pdf:enabled').waitFor();
    assert.equal(await src.inputValue(), edited);
    await lang("en");
    await preview.locator('html[lang="en"] #pdf:enabled').waitFor();
    assert.equal(await src.inputValue(), enEdit);
    assert.equal(await preview.locator("#filename").textContent(), "method.yu");
    assert.equal(requests.filter(url => url.endsWith("yumark_preview_bg.wasm")).length, 1);
    assert.equal(requests.filter(url => url.endsWith("yumark_editor_wasm_bg.wasm")).length, 1);
    assert.equal(requests.filter(url => url.endsWith(".otf")).length, fontCount);
    await lang("ja");
    await preview.locator('html[lang="ja"] #pdf:enabled').waitFor();
    await page.setViewportSize({width:320,height:845});
    await preview.locator("#new-file").click();
    const create = preview.locator("#create-file");
    assert.ok(await create.evaluate(e => e.scrollWidth <= e.clientWidth));
    await preview.locator("#file-name").press("Escape");
    await checkCommandFix(preview, true);
    await exportPDF();
    await page.setViewportSize({width:390,height:845});
    for (const mode of [mark,code]) {
        await mode.click();
        assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
        if (mode === mark) {
            assert.ok(await preview.locator("html").evaluate(e => e.scrollWidth <= e.clientWidth));
            await exportPDF();
        }
        if (process.env.CAPTURE) await page.screenshot({path:process.env.CAPTURE+"/"+await mode.getAttribute("id")+".png"});
    }
    await page.reload();
    await mark.click();
    await preview.locator('html[lang="ja"] #pdf:enabled').waitFor();
    assert.equal(await src.inputValue(), edited);
    await lang("en");
    await preview.locator('html[lang="en"] #pdf:enabled').waitFor();
    assert.equal(await src.inputValue(), enEdit);
    // Changing the wave alters two drawings without moving the captions.
    // A stale canvas or a paint over the previous path will fail the return trip.
    await page.setViewportSize({width:1400,height:920});
    await lang("ja");
    await preview.locator('html[lang="ja"] #pdf:enabled').waitFor();
    await tab("main");
    const gallery = readFileSync(new URL("../../../examples/yumark_graphics/main.yu", import.meta.url), "utf8");
    const paint = async source => {
        await src.fill(source);
        await preview.locator("#pdf:enabled").waitFor();
        return canvas.evaluate(c => c.toDataURL());
    };
    const flowers = await paint(gallery);
    assert.ok(flowers !== await paint(gallery.replace("frequency = 4", "frequency = 3")));
    assert.ok(flowers === await paint(gallery));
    await exportPDF();
    // Changing only a marker shifts the following sibling across a digit boundary.
    const article = readFileSync(new URL("../../../examples/yumark_structure/main.yu", import.meta.url), "utf8");
    const nested = await paint(article);
    assert.ok(nested !== await paint(article.replace("9. ", "99. ")));
    assert.ok(nested === await paint(article));
    await exportPDF();
    for (const name of ["fences", "relations"]) {
        const fixture = new URL(`../../../notes/verification/yumark-${name}.yu`, import.meta.url);
        await src.fill(readFileSync(fixture, "utf8"));
        await preview.locator("#pdf:enabled").waitFor();
        await exportPDF();
    }
    const deck = new URL("../../../examples/yumark_steps/main.yu", import.meta.url);
    await src.fill(readFileSync(deck, "utf8"));
    await preview.locator("#pdf:enabled").waitFor();
    await preview.locator("#slide-toggle").click();
    await preview.locator("#slide-next").click();
    await code.click();
    await mark.click();
    await preview.locator('#paper canvas[data-page="1"]:not([hidden])').waitFor();
    assert.equal(await preview.locator("#slide-step").textContent(), "段階 2 / 3");
    if (process.env.CAPTURE) await page.screenshot({path:process.env.CAPTURE+"/slides.png"});
    await preview.locator("#slide-list button").last().click();
    await preview.locator('#paper canvas[data-page="3"]:not([hidden])').waitFor();
    await exportPDF();
    await code.click();
    await input.fill('say "手元の入力"');
    await mark.click();
    // A broken draft must remain recoverable even if the PDF is disabled.
    await src.fill("my broken =");
    await preview.locator("#error:not([hidden])").waitFor();
    await src.evaluate(() => localStorage.setItem("yumark:language","en"));
    page.once("dialog", d => d.dismiss());
    await preview.locator("#reset").click();
    assert.equal(await src.inputValue(), "my broken =");
    page.once("dialog", d => d.accept());
    await preview.locator("#reset").click();
    await page.waitForFunction(() => {
        const doc = document.querySelector("#yumark").contentDocument;
        return doc?.querySelector("#pdf:enabled") && doc.querySelector("#source").value.includes("manuscript::get()");
    });
    assert.equal(await src.evaluate(() => ["yumark:language","yumark:theme","yumark:draft:1:"+location.pathname,
        "yumark:draft:1:en:"+location.pathname].every(key => localStorage.getItem(key) === null)), true);
    await code.click();
    assert.equal(await input.inputValue(), 'say "手元の入力"');
    assert.deepEqual(errors,[]);
    console.log("Header tabs, shared editor typography, file list, lazy resources, bilingual drafts, theme changes, drawings, slide navigation and PDF download OK");
} finally {
    await browser?.close();
    server.httpServer.close();
}
