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
        assert.equal(await page.locator("#viewer").getAttribute("src"), href);
        const wait = page.waitForEvent("download");
        await page.locator("#download").click();
        const transfer = await wait;
        assert.equal(transfer.suggestedFilename(), "manuscript.pdf");
        await transfer.saveAs(join(process.argv[3], name + ".pdf"));
        await page.locator("#close").click();
    };
    await savePDF("article");
    const sample = new URL("../../../examples/yumark_sources/",import.meta.url);
    const article = await source.inputValue();
    const tab = name => page.locator(`nav button[title="${name}"]`).click();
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
    await source.fill(original);

    await tab("main.yu");
    await source.fill(text);
    await ready();
    await tab("refs.bib");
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
    await savePDF("toml");
    assert.ok((await output("sources")).equals(await output("toml")));

    // A manuscript handler can supply the bibliography without any
    // corresponding attachment, even in an offline browser.
    await tab("main.yu");
    const handler = snippets.find(code => code.includes("virtual.bib"));
    await source.fill(text.replace("write_article",handler+"\nwrite_article")
        .replace('"refs.bib"', "articles"));
    await savePDF("handler");
    assert.ok(!(await output("sources")).equals(await output("handler")));
    assert.deepEqual(errors,[]);
    console.log("Offline PDF export, stale revision, attachment and restore OK");
} finally {
    await browser?.close();
    await rm(downloadsPath, {recursive:true,force:true});
}
