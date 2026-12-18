// Test the production build. Nothing specific to composition is fetched
// by the code tab, and switching modes must not throw away either editor.
import assert from "node:assert/strict";
import {checkCommandFix, checkInspection} from "./check-inspection.mjs";
import {chromium} from "playwright-core";
import {preview} from "vite";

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
    await input.fill('say "手元の入力"');
    assert.ok((await mark.boundingBox()).y > (await code.boundingBox()).y);
    await code.focus();
    await code.press("ArrowDown");
    assert.ok(await mark.evaluate(e => e === document.activeElement));
    assert.ok(!requests.some(url => url.includes("/yumark/") || url.endsWith(".otf")));
    await mark.press("Enter");
    const preview = page.frameLocator("#yumark");
    await preview.locator("#pdf:enabled").waitFor();
    assert.equal(requests.filter(url => url.endsWith(".otf")).length, 3);
    assert.equal(requests.filter(url => url.endsWith("yumark_preview_bg.wasm")).length,1);
    if (process.env.CAPTURE) await page.screenshot({path:process.env.CAPTURE+"/mark.png"});
    await checkInspection(preview);
    const src = preview.locator("#source");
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
    assert.ok(await canvas.evaluate(c => c === window.originalCanvas &&
        getComputedStyle(c).colorScheme === "light" &&
        c.getContext("2d").getImageData(0,0,1,1).data.every(x => x === 255)));
    assert.equal(await src.inputValue(), edited);
    await lang("en");
    await preview.locator('html[lang="en"] #pdf:enabled').waitFor();
    assert.equal(await preview.locator("#state").textContent(), "Ready");
    assert.equal(await preview.locator("#count").textContent(), "2 pages");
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
    assert.equal(requests.filter(url => url.endsWith(".otf")).length, 3);
    await lang("ja");
    await preview.locator('html[lang="ja"] #pdf:enabled').waitFor();
    await page.setViewportSize({width:320,height:845});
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
    assert.deepEqual(errors,[]);
    console.log("Vertical tabs, lazy resources, bilingual drafts, theme changes and PDF download OK");
} finally {
    await browser?.close();
    server.httpServer.close();
}
