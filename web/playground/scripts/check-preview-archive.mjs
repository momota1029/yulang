// Verify the actual download, picker, reload and storage failure paths.
import assert from "node:assert/strict";
import {checkInspection} from "./check-inspection.mjs";
import {mkdtemp, readFile, rm} from "node:fs/promises";
import {homedir} from "node:os";
import {join} from "node:path";
import {pathToFileURL} from "node:url";
import {chromium} from "playwright-core";

// Sandboxed Chromium may have a private /tmp. Use a shared download folder.
const downloadsPath = await mkdtemp(join(homedir(), "yumark-download-"));
let browser;
try {
    browser = await chromium.launch({executablePath: process.env.CHROMIUM, downloadsPath});
    const page = await browser.newPage({viewport: {width: 1360, height: 940}, locale: "ja-JP"});
    page.setDefaultTimeout(20000);
    const errors = [];
    page.on("pageerror", e => errors.push(String(e)));
    const prompts = [];
    let accept = false;
    page.on("dialog", async d => {
        prompts.push(d.type());
        if (accept) await d.accept();
        else await d.dismiss();
    });
    await page.context().setOffline(true);
    await page.goto(pathToFileURL(process.argv[2]).href);
    const source = page.locator("#source");
    const tab = name => page.locator('nav button[title="' + name + '.yu"]').click();
    const file = async () => {
        const wait = page.waitForEvent("download");
        await page.locator("#save").click();
        const transfer = await wait;
        assert.equal(transfer.suggestedFilename(), "manuscript.yumark.json");
        return JSON.parse(await readFile(await transfer.path(), "utf8"));
    };
    const open = async book => {
        const dialog = page.waitForEvent("filechooser");
        await page.locator("#open").click();
        await (await dialog).setFiles({
            name: "book.yumark.json", mimeType: "application/json",
            buffer: Buffer.from(typeof book === "string" ? book : JSON.stringify(book)),
        });
    };
    const wait = text => page.getByText(text, {exact: true}).waitFor();
    await page.getByText("組版済み", {exact: true}).waitFor();
    if (process.argv[3]) await page.screenshot({path: process.argv[3]});
    const initial = await file();
    assert.deepEqual(Object.keys(initial.files).sort(), ["conclusion.yu", "experiment.yu", "introduction.yu", "main.yu", "method.yu"]);
    await checkInspection(page);
    await tab("introduction");
    const intro = (await source.inputValue()) + "\n日本語の追記。";
    await source.fill(intro);
    await tab("method");
    const incomplete = (await source.inputValue()) + "\n\\unknown; 書きかけの節。";
    await source.fill(incomplete);
    await page.locator("#error").waitFor({state: "visible"});
    await wait("下書き保存済み");
    const saved = await file();
    assert.equal(saved.files["introduction.yu"], intro);
    assert.equal(saved.files["method.yu"], incomplete);
    assert.equal(saved.active, "method.yu");
    await page.reload();
    await wait("下書きを復元");
    assert.equal(await source.inputValue(), incomplete);
    assert.deepEqual(await file(), saved);
    await page.locator("#error").waitFor({state: "visible"});

    // A partial archive, an unknown version and malformed JSON must not
    // replace even one file. Neither may a cancelled replacement.
    for (const bad of [{...saved, files: {"method.yu": ""}}, {...saved, version: 2}, "{", initial]) {
        const dialog = page.waitForEvent("dialog");
        await open(bad);
        await dialog;
        assert.deepEqual(await file(), saved);
    }
    assert.deepEqual(prompts, ["alert", "alert", "alert", "confirm"]);
    accept = true;
    await open(initial);
    await page.getByText("組版済み", {exact: true}).waitFor();
    assert.deepEqual(await file(), initial);

    // A chapter is a real source file. Editing one doesn't silently rewrite
    // the parent, and a diagnostic in an included chapter jumps back to it.
    const name = page.locator("#file-name");
    await page.locator("#new-file").click();
    for (const invalid of ["../outside.yu", "main", "main.yu", "test.pdf"]) {
        await name.fill(invalid);
        await name.press("Enter");
        assert.ok(await page.locator("#name-error").isVisible());
    }
    await name.fill("chapter1");
    await page.locator("#chapter").check();
    const embed = await page.locator("#embed-line").textContent();
    assert.equal(embed, "\\embed mod chapter1");
    await name.press("Enter");
    assert.equal(await page.locator("nav [aria-pressed=true]").textContent(), "chapter1.yu");
    const template = "emit manuscript::get()\n\n...\n\n";
    assert.equal(await source.inputValue(), template);
    assert.ok(await source.evaluate(e => document.activeElement === e && e.selectionStart === e.value.length));
    await source.fill(template + "\\unknown()");
    await tab("main");
    assert.equal(await source.inputValue(), initial.files["main.yu"]);
    await source.fill(initial.files["main.yu"] + "\n" + embed + "\n");
    await page.locator("#error button").filter({hasText:"chapter1.yu"}).click();
    assert.equal(await page.locator("#filename").textContent(), "chapter1.yu");
    await source.fill(template + "追補の章。");
    await page.locator("#pdf:enabled").waitFor();

    const upload = async (filename, body) => {
        const chooser = page.waitForEvent("filechooser");
        await page.locator("#attach").click();
        await (await chooser).setFiles({name: filename, mimeType:"text/plain", buffer:Buffer.from(body)});
    };
    await upload("notes.yu", "my x = 1\r\n");
    await page.locator('nav button[title="notes.yu"]').waitFor();
    await wait("下書き保存済み");
    const extra = await file();
    assert.equal(extra.active, "notes.yu");
    assert.equal(extra.files["chapter1.yu"], template + "追補の章。");
    assert.equal(extra.files["notes.yu"], "my x = 1\n");
    await page.reload();
    await wait("下書きを復元");
    assert.deepEqual(await file(), extra);
    await open(initial);
    await page.locator('nav button[title="chapter1.yu"]').waitFor({state:"detached"});
    await open(extra);
    await page.locator('nav button[title="chapter1.yu"]').waitFor();
    assert.deepEqual(await file(), extra);
    await page.locator("#pdf:enabled").waitFor();

    await open(saved);
    await page.locator("#error").waitFor({state: "visible"});
    assert.deepEqual(await file(), saved);
    await tab("introduction");
    assert.equal(await source.inputValue(), intro);

    // Unload before the debounce interval, then deny the next storage write.
    await source.fill(intro + "追補");
    await page.reload();
    await wait("下書きを復元");
    assert.equal(await source.inputValue(), intro + "追補");
    await page.evaluate(() => {
        Storage.prototype.setItem = () => { throw new DOMException("full", "QuotaExceededError"); };
    });
    await source.fill(intro + "別案");
    await wait("下書き未保存 · ファイルに保存");
    assert.equal((await file()).files["introduction.yu"], intro + "別案");
    // Switching the offline sample still preserves both drafts in memory.
    await page.locator("#theme").selectOption("dark");
    await page.locator("#language").selectOption("en");
    await page.locator('html[lang="en"][data-resolved-theme="dark"] #pdf:enabled').waitFor();
    assert.match(await source.inputValue(), /Where should a page end/);
    assert.match(await source.inputValue(), /use std::mark::amsmath::\{\*, write_article\}/);
    const en = (await source.inputValue()) + "\n\nOffline note.";
    await source.fill(en);
    await page.locator("#language").selectOption("ja");
    assert.equal(await source.inputValue(), intro + "別案");
    await page.locator("#language").selectOption("en");
    assert.equal(await source.inputValue(), en);
    await wait("Draft not saved · Save to file");
    assert.deepEqual(errors, []);
    console.log(browser.version(), "offline chapters, file import, draft, download, reload, import, invalid archives, cancellation and quota error OK");
} finally {
    await browser?.close();
    await rm(downloadsPath, {recursive: true, force: true});
}
