// Export real files through the browser, then inspect them with the native census.
import assert from "node:assert/strict";
import {mkdtemp, readFile, rm} from "node:fs/promises";
import {homedir} from "node:os";
import {join} from "node:path";
import {pathToFileURL} from "node:url";
import {chromium} from "playwright-core";

const downloadsPath = await mkdtemp(join(homedir(), "yumark-pdf-"));
let browser;
try {
    browser = await chromium.launch({executablePath: process.env.CHROMIUM, downloadsPath});
    const page = await browser.newPage({viewport: {width: 1360, height: 940}, locale: "ja-JP"});
    page.setDefaultTimeout(18000);
    const errors = [];
    page.on("pageerror", e => errors.push(String(e)));
    await page.context().setOffline(true);
    await page.goto(pathToFileURL(process.argv[2]).href);
    const pdf = page.locator("#pdf"), source = page.locator("#source");
    const ready = async () => {
        await page.locator("#pdf:enabled, #error:not([hidden])").first().waitFor();
        assert.ok(await pdf.isEnabled(), await page.locator("#error").textContent());
    };
    const savePDF = async name => {
        await ready();
        await pdf.click();
        await page.locator("#document[open], #error:not([hidden])").first().waitFor();
        assert.ok(await page.locator("#document").isVisible(), await page.locator("#error").textContent());
        const href = await page.locator("#download").getAttribute("href");
        assert.match(href, /^blob:/);
        // A browser without an inline PDF viewer must still offer the same
        // exported file, but must not navigate the hidden iframe.
        const fallback = await page.evaluate(() => navigator.pdfViewerEnabled === false);
        const viewer = page.locator("#viewer"), notice = page.locator("#no-viewer");
        if (fallback) {
            assert.ok(await viewer.isHidden());
            assert.ok(await notice.isVisible());
            assert.equal(await viewer.getAttribute("src"), null);
        } else {
            assert.ok(await viewer.isVisible());
            assert.ok(await notice.isHidden());
            assert.equal(await viewer.getAttribute("src"), href);
        }
        const wait = page.waitForEvent("download");
        await page.locator("#download").click();
        const transfer = await wait;
        assert.equal(transfer.suggestedFilename(), "manuscript.pdf");
        await transfer.saveAs(join(process.argv[3], name + ".pdf"));
        await page.locator("#close").click();
    };
    await savePDF("article");
    await page.locator("#theme").selectOption("dark");
    await page.locator("#language").selectOption("en");
    await page.locator('html[lang="en"][data-resolved-theme="dark"]').waitFor();
    await savePDF("article-en");
    await page.locator("#language").selectOption("ja");
    await page.locator("#theme").selectOption("light");
    await ready();
    const sample = new URL("../../../examples/yumark_sources/",import.meta.url);
    const article = await source.inputValue();
    const tab = name => page.locator(`nav button[title="${name}"]`).click();
    const jump = async (file, text, token, selection = token) => {
        const at = text.indexOf(token);
        assert.ok(at >= 0);
        const line = text.slice(0, at).split("\n").length;
        const error = page.locator("#error");
        await error.waitFor();
        assert.ok(await pdf.isDisabled());
        assert.equal(await page.locator("#download").getAttribute("href"), null);
        const button = error.locator("button");
        assert.equal(await button.count(), 1, await error.textContent());
        assert.equal(await button.textContent(), file + " の " + line + " 行目へ");
        await tab("main.yu");
        await button.click();
        assert.equal(await source.inputValue(), text);
        assert.deepEqual(await source.evaluate(s => [s.selectionStart, s.selectionEnd]),
            [at, at + selection.length]);
    };
    const at = index => source.evaluate((s, i) => {s.focus(); s.setSelectionRange(i, i);}, index);
    const output = name => readFile(join(process.argv[3], name + ".pdf"));
    const guide = await readFile(new URL("README.md", sample), "utf8");
    const snippets = [...guide.matchAll(/```yu\n([\s\S]*?)\n```/g)].map(match => match[1]);
    const text = await readFile(new URL("main.yu",sample),"utf8");
    await source.fill(text);
    assert.ok(await pdf.isDisabled());
    assert.equal(await page.locator("#download").getAttribute("href"),null);
    await page.locator("#error").waitFor();
    assert.match(await page.locator("#error").textContent(),/refs\.bib/);
    assert.ok(await pdf.isDisabled());
    assert.equal(await page.locator("#error button").count(), 0);
    await page.locator("#attachment").setInputFiles({
        name: "refs.bib", mimeType: "text/plain", buffer: await readFile(new URL("refs.bib",sample)),
    });
    await page.locator('nav button[title="refs.bib"]').waitFor();
    await savePDF("sources");
    const original = await source.inputValue();
    const edited = original.replace("検証記録", "再検証記録");

    // Move the paper's two work values to the attached catalogue. The
    // custom formatter in the last chapter preserves the original PDF.
    await tab("main.yu");
    await source.fill(article);
    await tab("conclusion.yu");
    const chapter = await source.inputValue();
    const books = snippets.find(code => code.includes("my books()"));
    assert.ok(books && chapter.includes("emit manuscript::get()"));
    await source.fill(books + "\n\n" + chapter.slice(chapter.indexOf("emit manuscript::get()")));
    await savePDF("article-bib");
    assert.ok((await output("article-bib")).equals(await output("article")));
    const archive = page.waitForEvent("download");
    await page.locator("#save").click();
    await (await archive).saveAs(join(process.argv[3], "article.yumark.json"));

    await tab("refs.bib");
    await source.fill(edited);
    await savePDF("article-edited");
    assert.ok(!(await output("article-edited")).equals(await output("article")));
    // Editing only the attached source changes both the key set and the
    // summaries, even while the previous PDF is still on screen.
    const replacement = "check-new:2026";
    await source.fill(edited.replace("misc{check,", "misc{" + replacement + ","));
    const missing = page.locator("#error button");
    await missing.waitFor();
    await missing.click();
    const selected = () => source.evaluate(s => s.value.slice(s.selectionStart, s.selectionEnd));
    assert.equal(await selected(), "check");
    assert.equal(await page.locator("#filename").textContent(), "method.yu");
    // A hyphen and a colon require a quoted key. Check that the short
    // form only offers identifiers, then switch to quotes for this rename.
    const choices = page.locator("#names .citation");
    await source.press("Control+Space");
    await choices.first().waitFor();
    assert.deepEqual(await choices.evaluateAll(rows => rows.map(row => row.value)), ["rules"]);
    await source.press("Escape");
    const method = await source.inputValue();
    assert.ok(method.includes("\\bib:check;"));
    await source.fill(method.replace("\\bib:check;", '\\bib("check")'));
    await missing.waitFor();
    await missing.click();
    assert.equal(await selected(), "check");
    await source.press("ArrowRight");
    await source.press("Control+Space");
    await choices.first().waitFor();
    assert.deepEqual(await choices.evaluateAll(rows => rows.map(row => row.value)), [replacement]);
    assert.match(await choices.first().locator("small").textContent(), /再検証記録、2026年/);
    await choices.first().click();
    await savePDF("article-renamed");
    assert.ok((await output("article-renamed")).equals(await output("article-edited")));
    await source.press("Shift+F12");
    await choices.first().waitFor();
    assert.deepEqual(await choices.evaluateAll(rows => rows.map(row => row.value)), ["refs.bib"]);
    assert.match(await choices.first().textContent(), /3 行目.*check-new:2026/);
    await source.press("Enter");
    assert.equal(await page.locator("#filename").textContent(), "refs.bib");
    assert.equal(await selected(), replacement);
    await page.locator("#mirror .label").filter({hasText:replacement}).waitFor();
    await page.locator("#mirror .property").filter({hasText:"journal"}).first().waitFor();
    await tab("method.yu");
    await source.press("F12");
    await page.locator("#filename").filter({hasText:"conclusion.yu"}).waitFor();
    assert.equal(await selected(), "\\books()");
    await tab("method.yu");
    await source.fill(method);
    await tab("refs.bib");
    await source.fill(original);
    await ready();

    await tab("main.yu");
    await source.fill(text);
    await ready();
    await tab("refs.bib");
    // Offsets after non-BMP text refer to the exact failing revision.
    // A missing "=" is an insertion point. The duplicate is a range.
    const broken = original.replace("検証記録", "検証📚記録").replace("year =", "year ?");
    await source.fill(broken);
    await jump("refs.bib", broken, "?", "");
    const duplicate = broken.replace("year ?", "TITLE = {重複}, year =");
    await source.fill(duplicate);
    await jump("refs.bib", duplicate, "TITLE");
    const orphan = original.replace("journal = notes", "crossref = {orphan}");
    await source.fill(orphan);
    await jump("refs.bib", orphan, "orphan");
    await source.fill(original + original);
    await page.locator("#error").waitFor();
    assert.ok(await pdf.isDisabled());
    await source.fill(edited);
    await savePDF("edited");
    await page.waitForFunction(() => document.getElementById("draft").textContent.includes("済み"));
    await page.reload();
    await ready();
    assert.equal(await source.inputValue(),edited);
    await savePDF("restored");
    await tab("main.yu");
    await source.fill(text.replace("refs.bib","src.toml"));
    await page.locator("#error").waitFor();
    assert.match(await page.locator("#error").textContent(),/src\.toml/);
    await page.locator("#attachment").setInputFiles({
        name: "src.toml", mimeType: "text/plain", buffer: await readFile(new URL("refs.toml",sample)),
    });
    await page.locator('nav button[title="src.toml"]').waitFor();
    const toml = await source.inputValue();
    const badYear = toml.replace("year = 2026", "# 検証📚記録\nyear = []");
    await source.fill(badYear);
    await jump("src.toml", badYear, "[]");
    await page.keyboard.insertText("2026");
    await savePDF("repaired");
    assert.ok((await output("sources")).equals(await output("repaired")));
    await source.fill(toml);
    await savePDF("toml");
    assert.ok((await output("sources")).equals(await output("toml")));

    // Both attachments define the same keys. Show file choices even if
    // only one of the attachments was used by the rendering.
    await tab("refs.bib");
    await source.fill("% 文献📚\n" + original);
    await tab("main.yu");
    const main = await source.inputValue();
    const keyAt = main.indexOf('"check"') + 1;
    assert.ok(keyAt > 0);
    await source.fill(main.replace('"check"', '""'));
    await page.locator("#error").waitFor();
    await at(keyAt);
    await source.press("Control+Space");
    await choices.first().waitFor();
    assert.deepEqual(await choices.evaluateAll(rows => rows.map(row => row.value)), ["check", "rules"]);
    assert.match(await choices.first().textContent(), /添付資料.*refs.bib、src.toml/);
    assert.ok(await pdf.isDisabled());
    await source.press("Enter");
    assert.equal(await source.inputValue(), main);
    await ready();
    await source.press("Shift+F12");
    await choices.first().waitFor();
    assert.deepEqual(await choices.evaluateAll(rows => rows.map(row => row.value)), ["refs.bib", "src.toml"]);
    assert.match(await choices.first().textContent(), /4 行目.*check/);
    await source.press("ArrowDown");
    await source.press("Enter");
    assert.equal(await page.locator("#filename").textContent(), "src.toml");
    assert.equal(await selected(), "check");
    await page.locator("#mirror .label").filter({hasText:"check"}).waitFor();
    assert.equal(await page.locator("#mirror").textContent(), toml + "\n");
    await tab("main.yu");
    await source.press("Shift+F12");
    await choices.first().click();
    assert.equal(await selected(), "check");
    assert.equal(await page.locator("#filename").textContent(), "refs.bib");
    assert.ok(await pdf.isEnabled());

    // A manuscript handler can supply the bibliography without any
    // corresponding attachment, even in an offline browser.
    await tab("main.yu");
    const handler = snippets.find(code => code.includes("virtual.bib"));
    // A handler may answer with the same bytes as a real attachment.
    // It owns that text. Navigation into the attachment would be spurious.
    const virtual = "@misc{rules, title ? {題}}";
    await tab("refs.bib");
    await source.fill(virtual);
    await tab("main.yu");
    const withArticles = code => text.replace('"refs.bib"', "articles")
        .replace("write_article", code + "\nwrite_article");
    const shadow = handler.replace("virtual.bib", "refs.bib").replace(/k "@misc.*"/, 'k "' + virtual + '"');
    await source.fill(withArticles(shadow));
    await page.locator("#error").waitFor();
    assert.match(await page.locator("#error").textContent(), /refs\.bib.*expected equals/);
    assert.equal(await page.locator("#error button").count(), 0);
    assert.ok(await pdf.isDisabled());
    await source.fill(withArticles(handler));
    await savePDF("handler");
    assert.ok(!(await output("sources")).equals(await output("handler")));
    // A malformed attachment has no navigable ranges left from past
    // editions. Search does not assert that any hit supplied the paper.
    const body = await source.inputValue();
    await at(body.indexOf('bib("check")') + 6);
    await source.press("Shift+F12");
    await choices.first().waitFor();
    assert.deepEqual(await choices.evaluateAll(rows => rows.map(row => row.value)), ["src.toml"]);
    assert.match(await page.locator("#names [role=status]").textContent(), /refs\.bib/);
    await source.press("Escape");
    assert.ok(await page.locator("#names").isHidden());
    assert.ok(await pdf.isEnabled());
    assert.deepEqual(errors,[]);
    console.log("Offline PDF export, stale revision, attachment and restore OK");
} finally {
    await browser?.close();
    await rm(downloadsPath, {recursive:true,force:true});
}
