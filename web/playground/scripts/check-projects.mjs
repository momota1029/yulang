// Exercise the staged JS, Wasm and download in a real browser, then move
// that same ZIP to a fresh browser profile without any IndexedDB records.
import assert from "node:assert/strict";
import {mkdtemp, readFile, rm} from "node:fs/promises";
import {homedir} from "node:os";
import {join} from "node:path";
import {chromium} from "playwright-core";
import {preview} from "vite";
import {BlobReader, ZipReader, Uint8ArrayWriter} from "@zip.js/zip.js";
import {unbundle} from "../projects/bundle.js";
import {decode} from "../preview/archive.js";

const downloadsPath = await mkdtemp(join(homedir(), "yumark-projects-"));
const server = await preview({preview: {host: "127.0.0.1", port: 0}});
const base = server.resolvedUrls.local[0];
const url = base + "yumark/projects/index.html?lang=ja";
const errors = [];
let browser;
async function open() {
    const context = await browser.newContext({locale: "ja-JP", viewport: {width: 1360, height: 900}});
    const page = await context.newPage();
    page.setDefaultTimeout(20000);
    page.on("pageerror", e => errors.push(e.message));
    await page.goto(url);
    await page.waitForSelector("#empty:not([hidden])");
    return page;
}
const shot = (p, name) => process.env.CAPTURE && p.screenshot({path: join(process.env.CAPTURE, name + ".png")});

async function create(p, template, title) {
    await p.click('[data-start="' + template + '"]');
    await p.fill("#fields input", title);
    await p.click("#submit");
    await p.waitForSelector("#source:enabled");
    assert.equal(await p.innerText("h1"), title);
    await p.waitForSelector("#pdf:enabled");
}

async function download(p, source, pdf) {
    await p.locator("#tools button").last().click();
    const boxes = p.locator(".check input");
    await boxes.first().setChecked(source);
    await boxes.last().setChecked(pdf);
    if (source && pdf) await shot(p, "download");
    const transfer = p.waitForEvent("download", {timeout: 60000});
    await p.click("#submit");
    const result = await transfer;
    const bytes = await readFile(await result.path());
    assert.match(result.suggestedFilename(), /\.zip$/);
    const zip = new Blob([bytes]);
    const reader = new ZipReader(new BlobReader(zip), {useWebWorkers: false, checkCrc32: true});
    const entries = await reader.getEntries();
    const proofs = entries.filter(e => e.filename.endsWith(".pdf"));
    assert.equal(proofs.length, pdf ? 2 : 0);
    for (const entry of proofs) {
        const data = await entry.getData(new Uint8ArrayWriter());
        assert.equal(Buffer.from(data.subarray(0, 5)).toString(), "%PDF-");
    }
    await reader.close();
    if (source) assert.equal((await unbundle(zip, decode)).length, 2);
    else assert.equal(entries.length, 2);
    return {name: result.suggestedFilename(), mimeType: "application/zip", buffer: bytes};
}

try {
    browser = await chromium.launch({executablePath: process.env.CHROMIUM, downloadsPath});
    const p = await open();
    await p.click("#new-folder");
    await p.fill("#fields input", "研究ノート");
    await p.click("#submit");
    await p.waitForSelector("#folders [aria-current]");
    await create(p, "empty", "春学期のゼミ");
    const manuscript = (await p.inputValue("#source")).replace("無題", "春学期のゼミ");
    await p.fill("#source", manuscript);
    await p.setInputFiles("#attachment", {name: "データ.csv", mimeType: "text/csv", buffer: Buffer.from("年,値\n2026,1\n")});
    await p.waitForFunction(() => document.querySelector("#filename").textContent === "データ.csv");
    await p.click("#back");
    await p.waitForSelector(".project");
    await p.click("#folders button");
    await create(p, "en", "A note on pagination");
    await shot(p, "proof");
    await p.click("#back");
    await p.waitForSelector("#rows .row:nth-child(2)");
    await create(p, "ja", "余白と改ページ");
    await p.click("#back");
    await p.waitForSelector("#rows .row:nth-child(3)");
    await p.locator("#rows [aria-pressed]").first().click();
    await p.waitForSelector('#rows [aria-pressed="true"]');
    await shot(p, "library");
    await p.check("#all");
    await p.locator("#rows input").first().uncheck();
    assert.equal(await p.innerText("#count"), "2");
    // Canceling an empty export must not disable the next dialog.
    await p.locator("#tools button").last().click();
    await p.locator(".check input").first().uncheck();
    assert.ok(await p.isDisabled("#submit"));
    await p.click("#cancel");
    await p.click("#new");
    assert.ok(await p.isEnabled("#submit"));
    await p.click("#cancel");
    const zip = await download(p, true, true);
    await p.click("#folders button");
    assert.equal(await p.locator(".project").count(), 2);
    await download(p, false, true);
    await download(p, true, false);

    const other = await open();
    await other.setInputFiles("#file", zip);
    await other.click("#submit");
    await other.waitForSelector("#rows .row:nth-child(2)");
    assert.equal(await other.locator("#rows .folder").allTextContents().then(a => a.join("|")), "研究ノート|研究ノート");
    await other.setViewportSize({width: 360, height: 780});
    await other.check("#all");
    assert.ok(await other.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
    await shot(other, "phone");
    await other.click("#clear");
    await other.locator(".project", {hasText: "春学期"}).click();
    await other.waitForSelector("#source:enabled");
    assert.equal(await other.inputValue("#source"), "年,値\n2026,1\n");
    await other.click('nav button[title="main.yu"]');
    assert.equal(await other.inputValue("#source"), manuscript);
    await other.waitForSelector("#pdf:enabled");

    // A stale tab must keep its own copy available for download.
    const stale = await other.context().newPage();
    await stale.goto(other.url());
    await stale.waitForSelector("#source:enabled");
    await other.fill("#source", "my x =");
    await other.waitForFunction(() => document.querySelector("#draft").textContent === "保存済み");
    await stale.fill("#source", "another change");
    await stale.waitForSelector("#draft[data-failed]");
    const local = stale.waitForEvent("download");
    await stale.click("#save");
    assert.equal(JSON.parse(await readFile(await (await local).path(), "utf8")).files["データ.csv"], "another change");
    await other.click("#back");
    await other.waitForSelector("#rows .row:nth-child(2)");
    await other.locator("#tools button").last().click();
    await other.locator(".check input").last().check();
    await other.click("#submit");
    await other.waitForSelector("#feedback.error", {timeout: 60000});
    assert.match(await other.innerText("#feedback"), /春学期のゼミ/);
    await other.click("#cancel");
    await download(other, true, false);
    await other.reload();
    await other.waitForSelector("#rows .row:nth-child(2)");
    await other.check("#all");
    await other.locator("#tools button").first().click();
    await other.fill("#fields input", "新しいフォルダ");
    await other.click("#submit");
    await other.waitForFunction(() => document.querySelector("h1").textContent === "新しいフォルダ");
    await other.check("#all");
    await other.locator("#tools button").nth(1).click();
    await other.click("#submit");
    await other.waitForSelector("#empty:not([hidden])");
    await other.click("#menu");
    await other.locator("#views button").last().click();
    await other.check("#all");
    await other.locator("#tools button").first().click();
    await other.waitForSelector("#empty:not([hidden])");
    await other.click("#menu");
    await other.locator("#views button").first().click();
    assert.equal(await other.locator(".project").count(), 2);
    await stale.getByRole("button", {name: "コピーを保存"}).click();
    await stale.waitForSelector("#rows .row:nth-child(3)");
    await stale.locator(".project", {hasText: "春学期のゼミのコピー"}).click();
    await stale.waitForSelector("#source:enabled");
    assert.equal(await stale.inputValue("#source"), "another change");
    await stale.close();

    // Importing a bad file alongside a valid project must not add either.
    await p.setInputFiles("#file", [zip, {name: "bad.yumark.json", mimeType: "application/json", buffer: Buffer.from("{}")}]);
    await p.click("#submit");
    await p.waitForSelector("#feedback.error");
    await p.click("#cancel");
    await p.reload();
    await p.waitForSelector("#rows .row:nth-child(3)");
    assert.equal(await p.locator(".project").count(), 3);
    await p.fill("#search", "春学期");
    assert.equal(await p.locator(".project").count(), 1);
    await p.locator("#rows button").last().click();
    await p.locator("#fields button").nth(1).click();
    await p.fill("#fields input", "年度末のゼミ");
    await p.click("#submit");
    await p.waitForSelector("#rows .row:nth-child(3)");
    assert.equal(await p.locator("#rows .project", {hasText: "年度末のゼミ"}).count(), 1);
    // A visit to /yumark/ has its own draft, separate from /yumark/index.html.
    await p.goto(base + "yumark/");
    await p.waitForSelector("#source:enabled");
    await p.fill("#source", manuscript);
    await p.waitForFunction(() => document.querySelector("#draft").textContent === "下書き保存済み");
    const link = await p.locator("#projects-link").evaluate(a => a.href);
    assert.equal(link, url);
    await p.goto(link);
    await p.click("#new");
    await p.locator("#fields select").first().selectOption("preview");
    await p.click("#submit");
    await p.waitForSelector("#source:enabled");
    assert.equal(await p.inputValue("#source"), manuscript);
    await p.fill("#source", manuscript + "\n");
    await p.click("#back");
    await p.waitForSelector("#rows .row:nth-child(4)");
    assert.equal(await p.evaluate(() => JSON.parse(localStorage.getItem("yumark:draft:1:/yumark/")).files["main.yu"]), manuscript);
    assert.deepEqual(errors, []);
    console.log("Project autosave, folders, batch PDFs and sources, cross-profile restore, conflict, failed PDF, mobile and trash passed.");
} finally {
    await browser?.close();
    await server.close();
    await rm(downloadsPath, {recursive: true, force: true});
}
