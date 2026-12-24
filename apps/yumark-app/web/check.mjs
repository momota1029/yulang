// Pass the directory containing the four apps from the README.
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {createServer} from "node:http";
import {createRequire} from "node:module";
import {join} from "node:path";
import {pathToFileURL} from "node:url";
import {render} from "./render.mjs";

const requirePlayground = createRequire(new URL("../../../web/playground/package.json", import.meta.url));
const {chromium} = requirePlayground("playwright-core");
const [dir] = process.argv.slice(2);
assert.ok(dir, "usage: node check.mjs DIRECTORY");

const browser = await chromium.launch({executablePath: process.env.CHROMIUM});
try {
    const url = file => pathToFileURL(join(dir, file + ".html")).href;
    const plain = await browser.newPage({javaScriptEnabled: false});
    await plain.context().setOffline(true);
    await plain.goto(url("latency"));
    assert.equal(await plain.locator("output").innerText(), "3 件中 2 件\n合計 113 ms");
    assert.match(await plain.locator('[data-id="log"]').inputValue(), /^GET \/api\/users/);
    await plain.goto(url("variance"));
    assert.equal(await plain.locator('[data-id="scaled"]').innerText(), "Var(√n X₁) = 2/3");
    assert.equal(await plain.locator("button:visible").count(), 0);
    await plain.close();

    const fake = render({screen: [{
        kind: "editor", id: '"><b id="bad">', action: "load", value: "\n</textarea><b>&cat</b>",
    }]});
    const page = await browser.newPage({locale: "ja-JP"});
    page.setDefaultTimeout(12_000);
    await page.setContent(fake);
    assert.equal(await page.locator("textarea").inputValue(), "\n</textarea><b>&cat</b>");
    assert.equal(await page.locator("b").count(), 0);
    const errors = [];
    const fetched = [];
    page.on("pageerror", e => errors.push(String(e)));
    page.on("request", r => {
        if (/^https?:/.test(r.url())) errors.push(r.url());
        if (r.resourceType() === "script" && r.url().startsWith("file:")) fetched.push(r.url());
    });
    await page.context().setOffline(true);
    const load = async file => {
        fetched.length = 0;
        await page.goto(url(file));
        assert.equal(fetched.length, 0);
        assert.equal(page.workers().length, 0);
        assert.equal(await page.locator("[role=alert]").textContent(), "");
    };
    const control = id => page.locator('[data-id="' + id + '"]');
    const settled = () => page.waitForFunction(() => !document.querySelector("[role=status]").textContent);
    const click = async id => {
        await control(id).click();
        await settled();
    };

    await load("book");
    await page.getByRole("button", {name: "章一覧"}).click();
    assert.equal(fetched.length, 0);
    await page.getByRole("button", {name: "作業", exact: true}).click();
    await click("add");
    assert.equal(fetched.length, 2);
    await click("add");
    assert.equal(await control("outline").inputValue(), "第1章\n第2章");
    assert.equal(await control("status").textContent(), "追加　第2章");
    const original = await control("manuscript").elementHandle();
    const body = "物語\n\n</textarea><b>猫と鳥</b> 💡";
    await control("manuscript").fill(body);
    await control("manuscript").evaluate(el => el.setSelectionRange(2, 5));
    await settled();
    assert.equal(await control("status").textContent(), "原稿を編集");
    assert.deepEqual(await original.evaluate(el => [el.isConnected, el.selectionStart, el.selectionEnd]),
        [true, 2, 5]);

    await control("outline").evaluate(el => {
        el.dispatchEvent(new CompositionEvent("compositionstart"));
        el.value = "た";
        el.dispatchEvent(new InputEvent("input", {isComposing: true, bubbles: true}));
    });
    // Wait through the host's debounce interval during composition.
    await page.waitForTimeout(160);
    assert.equal(await control("status").textContent(), "原稿を編集");
    await control("outline").evaluate(el => {
        el.value = "旅\n橋の上";
        el.dispatchEvent(new CompositionEvent("compositionend"));
    });
    await page.getByRole("button", {name: "章一覧"}).click();
    await settled();
    assert.equal(await control("chapters-list").textContent(), "旅\n橋の上");
    assert.ok(await control("chapters-list").isVisible());
    assert.equal(await control("manuscript").inputValue(), body);
    assert.equal(await page.locator("#screen b").count(), 0);
    assert.equal(fetched.length, 2);
    await page.setViewportSize({width: 375, height: 780});
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));

    await load("studio");
    await click("remove");
    assert.match(await page.locator("[role=alert]").textContent(), /校正待ちの項目はありません/);
    assert.equal(await control("count").textContent(), "0 件");
    assert.equal(fetched.length, 0);
    await click("add");
    assert.equal(await control("count").textContent(), "1 件");
    assert.equal(await page.locator("[role=alert]").textContent(), "");
    await control("memo").fill("脚注");
    await click("remove");
    assert.equal(await control("memo").inputValue(), "脚注");
    assert.equal(await control("count").textContent(), "0 件");

    await load("latency");
    assert.equal(await control("result").textContent(), "3 件中 2 件\n合計 113 ms");
    await control("minimum").fill("bad");
    await page.locator("#discard").waitFor();
    assert.equal(await control("minimum").inputValue(), "bad");
    assert.match(await page.locator("[role=alert]").textContent(), /0 以上の整数/);
    await page.locator("#discard").click();
    assert.equal(await control("minimum").inputValue(), "30");
    assert.equal(await control("result").textContent(), "3 件中 2 件\n合計 113 ms");
    await control("minimum").fill("50");
    await settled();
    assert.equal(await control("result").textContent(), "3 件中 1 件\n合計 72 ms");
    await control("minimum").fill("050");
    await settled();
    assert.equal(await control("minimum").inputValue(), "50");
    await control("log").fill("GET /api/猫 took 68 ms\nGET /api/a took 155 ms extra\nGET /api/items took invalid ms");
    await settled();
    assert.equal(await control("result").textContent(), "1 件中 1 件\n合計 68 ms");
    await click("clear");
    assert.equal(await control("result").textContent(), "0 件中 0 件\n合計 0 ms");
    await click("example");
    assert.equal(await control("result").textContent(), "3 件中 1 件\n合計 72 ms");
    assert.equal(fetched.length, 2);

    await load("variance");
    for (const n of [100, 2, 10, 1000]) {
        await click("n" + n);
        assert.equal(await control("unit").textContent(), "n = " + n + "　Var(X₁) = 1/" + (n + 1));
        assert.equal(await control("scaled").textContent(), "Var(√n X₁) = " + n + "/" + (n + 1));
    }
    assert.equal(fetched.length, 0);
    assert.equal(page.workers().length, 0);
    await load("book");
    assert.equal(await control("manuscript").inputValue(), "");
    assert.equal(await control("outline").inputValue(), "");
    assert.deepEqual(errors, []);
    await checkDownloads(browser);
    console.log("Static HTML, offline apps, shared runtime, retry and deferred downloads passed.");
} finally {
    await browser.close();
}

async function checkDownloads(browser) {
    // Serve only the example pages and generated assets on a temporary
    // loopback port. Browser routing mocks would disable the HTTP cache.
    const downloads = [];
    let release, failOnce = false;
    const delayed = new Promise(resolve => { release = resolve; });
    const server = createServer(async (req, res) => {
        const path = req.url;
        if (!/^\/docs\/((latency|book)\.html|yumark-(app|code)-[a-f0-9]{24}\.js)$/.test(path)) {
            res.writeHead(404).end();
            return;
        }
        downloads.push(path);
        if (failOnce && path.includes("yumark-app-")) {
            failOnce = false;
            res.writeHead(503).end();
            return;
        }
        if (path.endsWith(".js")) {
            await delayed;
            res.setHeader("Cache-Control", "public, max-age=3600, immutable");
            res.setHeader("Content-Type", "text/javascript");
        } else res.setHeader("Content-Type", "text/html");
        res.end(readFileSync(join(dir, path.slice(6))));
    });
    try {
        await new Promise((resolve, reject) =>
            server.once("error", reject).listen(0, "127.0.0.1", resolve));
        const base = "http://127.0.0.1:" + server.address().port + "/docs/";
        const host = await browser.newPage();
        host.setDefaultTimeout(12_000);
        const settled = page => page.waitForFunction(() => !document.querySelector("[role=status]").textContent);
        await host.goto(base + "latency.html");
        assert.deepEqual(downloads, ["/docs/latency.html"]);
        const started = host.waitForRequest(/yumark-.*\.js$/);
        const minimum = host.locator('[data-id="minimum"]');
        await minimum.fill("40");
        await started;
        await minimum.fill("70");
        await host.locator('[data-id="log"]').fill("GET /api/a took 47 ms\nGET /api/b took 95 ms");
        release();
        await settled(host);
        assert.equal(await minimum.inputValue(), "70");
        assert.equal(await host.locator("output").textContent(), "2 件中 1 件\n合計 95 ms");
        await host.goto(base + "book.html");
        await host.locator('[data-id="add"]').click();
        await settled(host);
        assert.equal(await host.locator('[data-id="outline"]').inputValue(), "第1章");
        assert.equal(downloads.filter(path => path.includes("yumark-code-")).length, 1);
        assert.equal(downloads.filter(path => path.includes("yumark-app-")).length, 2);
        failOnce = true;
        const retry = await browser.newPage();
        retry.setDefaultTimeout(12_000);
        await retry.goto(base + "latency.html");
        await retry.locator('[data-id="minimum"]').fill("50");
        const again = retry.getByRole("button", {name: "再試行"});
        await again.waitFor();
        assert.equal(await retry.locator("output").textContent(), "3 件中 2 件\n合計 113 ms");
        await again.click();
        await settled(retry);
        assert.equal(await retry.locator("output").textContent(), "3 件中 1 件\n合計 72 ms");
    } finally {
        release();
        server.close();
        server.closeAllConnections();
    }
}
