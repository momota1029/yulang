// Use the same source files for HTML, the offline editor and native PDF.
import assert from "node:assert/strict";
import {mkdtemp, readFile, rm, writeFile} from "node:fs/promises";
import {homedir} from "node:os";
import {join} from "node:path";
import {pathToFileURL} from "node:url";
import {chromium} from "playwright-core";

const [preview, out] = process.argv.slice(2);
const downloadsPath = await mkdtemp(join(homedir(), "yumark-paths-"));
let browser;
try {
    browser = await chromium.launch({executablePath: process.env.CHROMIUM, downloadsPath});
    const page = await browser.newPage({locale: "ja-JP", viewport: {width: 1360, height: 940}});
    page.setDefaultTimeout(20000);
    const errors = [];
    page.on("pageerror", e => errors.push(String(e)));
    await page.context().setOffline(true);
    await page.goto(pathToFileURL(join(out, "article.html")).href);
    const links = await page.locator("a[href^='#']").evaluateAll(as =>
        as.map(a => !!document.getElementById(a.hash.slice(1))));
    assert.equal(links.length, 7);
    assert.ok(links.every(Boolean));
    const cells = await page.locator(".equations").last().locator("math").evaluateAll(items =>
        items.map(cell => {
            const {left, right} = cell.getBoundingClientRect();
            return {left, right, em: parseFloat(getComputedStyle(cell).fontSize),
                y: cell.querySelector("mo")?.getBoundingClientRect().y};
        }));
    assert.equal(cells.length, 8);
    assert.equal(cells[1].left, cells[5].left);
    assert.equal(cells[3].left, cells[7].left);
    assert.equal(cells[1].y, cells[3].y);
    assert.equal(cells[5].y, cells[7].y);
    assert.ok(Math.abs(cells[2].left - cells[1].right - 2 * cells[2].em) < 0.05);

    await page.addInitScript(() => {
        window.framesDrawn = 0;
        addEventListener("painted", () => window.framesDrawn++);
    });
    await page.goto(pathToFileURL(preview).href + "?measure");
    const source = page.locator("#source");
    const ready = async n => {
        await page.waitForFunction(last => window.framesDrawn > last || !document.querySelector("#error").hidden, n);
        assert.equal(await page.locator("#error").textContent(), "");
        await page.locator("#pdf:enabled").waitFor();
    };
    await ready(0);
    const book = {format: "yumark", version: 1, active: "main.yu", files: {}};
    // Version 1 archives must include the names of all sample chapters.
    for (const name of ["introduction.yu", "method.yu", "experiment.yu", "conclusion.yu"]) {
        book.files[name] = "";
    }
    for (const name of ["main.yu", "census.yu", "refs.bib"]) {
        book.files[name] = await readFile(new URL("../../../examples/yumark_paths/" + name, import.meta.url), "utf8");
    }
    const archive = join(out, "paths.yumark.json");
    await writeFile(archive, JSON.stringify(book));
    const count = () => page.evaluate(() => window.framesDrawn);
    const start = await count();
    const picker = page.waitForEvent("filechooser");
    await page.locator("#open").click();
    await (await picker).setFiles(archive);
    await ready(start);
    const original = book.files["main.yu"];
    assert.equal(await source.inputValue(), original);
    const save = async () => {
        await page.locator("#pdf").click();
        await page.locator("#document[open]").waitFor();
        const download = page.waitForEvent("download");
        await page.locator("#download").click();
        const pdf = await readFile(await (await download).path());
        await page.locator("#close").click();
        return pdf;
    };
    const native = await readFile(join(out, "yumark.pdf"));
    const before = await save();
    await writeFile(join(out, "browser.pdf"), before);
    assert.ok(before.equals(native), "initial PDF differs from native");
    const edit = async text => {
        const n = await count();
        await source.fill(text);
        await ready(n);
        return save();
    };
    // Swap the two complete expressions without changing the mathematics.
    const swapped = original.replace(/^(e &= .*) & (v &= .*)$/m, "$2 & $1");
    assert.notEqual(swapped, original);
    assert.ok(!(await edit(swapped)).equals(before));
    assert.ok((await edit(original)).equals(before));
    assert.deepEqual(errors, []);
    console.log("HTML columns, links, offline edits, PDF download and restoration OK");
} finally {
    await browser?.close();
    await rm(downloadsPath, {recursive: true, force: true});
}
