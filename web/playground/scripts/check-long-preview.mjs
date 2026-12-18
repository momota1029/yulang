// Run offline against the single-file build. A second path selects a
// paired comparison with an earlier build.
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {pathToFileURL} from "node:url";
import {chromium} from "playwright-core";

const [candidate, baseline, ...options] = process.argv.slice(2);
const pairs = options.includes("--five") ? 5 : 3;
const check = options.includes("--check");
const draft = options.includes("--draft");
if (draft) assert.ok(baseline && !check, "--draft needs a timing comparison");
const line = "段落の行数を数え、ページの余白を比べる。段落の前後には少なくとも二行を残す。";
const paragraph = "\n\n" + line.repeat(6);
const files = {};
if (draft) {
    for (const id of ["main", "method", "introduction", "conclusion", "experiment"]) {
        const name = id + ".yu";
        files[name] = readFileSync(new URL("../../../examples/yumark_article/" + name, import.meta.url),
            "utf8").replace(/\r\n?/g, "\n");
    }
}
const browser = await chromium.launch({executablePath: process.env.CHROMIUM});

async function run(path) {
    const page = await browser.newPage({viewport: {width: 940, height: 780}});
    try {
        page.setDefaultTimeout(30000);
        const errors = [];
        page.on("pageerror", e => errors.push(String(e)));
        await page.context().setOffline(true);
        if (draft) await page.addInitScript(({files, paragraph}) => {
            files["introduction.yu"] += paragraph.repeat(600);
            localStorage.setItem("yumark:draft:1:" + location.pathname, JSON.stringify({
                format: "yumark", version: 1, active: "main.yu", files,
            }));
        }, {files, paragraph});
        await page.addInitScript(() => {
            window.builds = 0;
            addEventListener("view", e => { window.view = e.detail; });
            addEventListener("painted", ({detail: {frame, elapsed}}) => {
                const {compile, execute, layout, paragraphs, reused} = frame;
                window.last = {compile, execute, layout, paragraphs, reused, elapsed, columns: frame.columns,
                    navigation: performance.now(), count: frame.count ?? frame.pages.length,
                    sent: frame.pages.length, entries: frame.map.entries.length};
                window.builds++;
            });
        });
        await page.goto(pathToFileURL(path).href + "?measure");
        async function result(n) {
            await page.waitForFunction(n => window.builds > n || !document.querySelector("#error").hidden, n);
            assert.equal(await page.locator("#error").isVisible(), false, await page.locator("#error").textContent());
            return page.evaluate(() => window.last);
        }
        const cold = await result(0);
        if (draft) {
            assert.equal(cold.count, 97);
            assert.equal(cold.reused, false);
            assert.deepEqual(errors, []);
            return cold;
        }
        const source = page.locator("#source");
        const tab = name => page.locator('nav button[title="' + name + '.yu"]').click();
        const input = (text, reset = false) => source.evaluate((el, [text, reset]) => {
            document.body.toggleAttribute("data-reset", reset);
            el.value = text;
            el.dispatchEvent(new Event("input"));
        }, [text, reset]);
        await tab("introduction");
        const original = await source.inputValue();
        const long = original + paragraph.repeat(600);
        await input(long);
        const expanded = await result(1);
        await tab("method");
        const method = await source.inputValue();
        const edited = method.replace("1^2+", "1^3+");
        assert.notEqual(method, edited);
        await input(edited);
        const edit = await result(2);
        assert.equal(edit.count, 97);
        assert.ok(edit.reused && edit.paragraphs > 600);
        assert.deepEqual(errors, []);
        if (baseline && !check) return {cold: cold.navigation, initialCompile: cold.compile,
            expanded: expanded.elapsed, expandedCompile: expanded.compile, edit};
        if (path === candidate) assert.ok(edit.columns > 0, "no packed columns reused");
        assert.ok(edit.sent <= 4 && edit.entries < 6000);
        const {count, digests} = await compareBook(page, input, edited, result);
        // The proof now wraps 163 inner placements in the method chapter.
        assert.equal(count, 138268 + 163);
        if (path === baseline) return digests;
        await checkJumps(page, source, input, edited, original);
        assert.deepEqual(errors, []);
        console.log(browser.version(), Buffer.byteLength(long), "bytes, 97 pages,", edit.columns, "columns reused,", count,
            "entries, incremental and fresh views, scroll, errors, jumps and shrink OK");
        return digests;
    } finally {
        await page.context().close();
    }
}

// Visit every page through the normal scroll path. Compare each group of
// commands and UTF-8 origins in the browser, without sending the book to Node.
async function compareBook(page, input, edited, result) {
    const collect = () => page.evaluate(async () => {
        const desk = document.querySelector("#desk");
        const stride = (document.querySelector("#paper").getBoundingClientRect().height - 24) / view.count;
        const digests = [];
        let count = 0;
        while (digests.length < view.count) {
            const next = digests.length;
            if (view.first > next || view.first + view.pages.length <= next) {
                desk.scrollTop = (next + 1) * stride;
                await new Promise((resolve, reject) => {
                    const timer = setTimeout(() => reject(Error("missing page " + next)), 5000);
                    addEventListener("view", () => { clearTimeout(timer); resolve(); }, {once: true});
                });
                continue;
            }
            const {first, pages, map} = view;
            if (pages.length > 5 || document.querySelectorAll("canvas").length !== pages.length ||
                map.entries.some(e => e.placement.page < first || e.placement.page >= first + pages.length)) {
                throw Error("bad page window");
            }
            for (let i = next; i < first + pages.length; i++) {
                const entries = map.entries.filter(e => e.placement.page === i);
                count += entries.length;
                const bytes = new TextEncoder().encode(JSON.stringify([pages[i - first], map.file, entries]));
                digests.push(Array.from(new Uint8Array(await crypto.subtle.digest("SHA-256", bytes))));
            }
        }
        return {digests, count};
    });
    const incremental = await collect();
    await input(edited, true);
    const fresh = await result(3);
    assert.equal(fresh.reused, false);
    assert.equal(fresh.count, 97);
    assert.deepEqual(await collect(), incremental);
    return incremental;
}

async function checkJumps(page, source, input, edited, original) {
    const jump = async i => {
        await page.evaluate(i => {
            const paper = document.querySelector("#paper");
            document.querySelector("#desk").scrollTop = i * (paper.getBoundingClientRect().height - 24) / view.count;
        }, i);
        await page.waitForFunction(i => {
            const canvas = document.querySelector('canvas[data-page="' + i + '"]');
            const desk = document.querySelector("#desk").getBoundingClientRect();
            return canvas && canvas.getBoundingClientRect().top < desk.bottom && canvas.getBoundingClientRect().bottom > desk.top;
        }, i);
    };
    await jump(96);
    const lastPages = () => page.evaluate(() => JSON.stringify([view.pages.slice(-2), view.map.entries.filter(e => e.placement.page >= 95)]));
    const end = await lastPages();
    await jump(0);
    // Supersede a valid candidate by an error. The accepted book must
    // still supply the old equation and map on a subsequent scroll.
    await source.evaluate(async (el, edited) => {
        const edit = text => { el.value = text; el.dispatchEvent(new Event("input")); };
        edit(edited.replace("1^3+", "1^4+"));
        await new Promise(r => setTimeout(r, 0));
        edit(edited + "\n\\unknown;");
    }, edited);
    await page.locator("#error").waitFor({state: "visible"});
    await jump(96);
    assert.equal(await lastPages(), end);
    assert.equal(await page.evaluate(() => builds), 4);
    await input(edited);
    await page.waitForFunction(() => builds === 5);
    await jump(48);
    await page.locator("#plus").click();
    assert.ok(await page.locator('canvas[data-page="48"]').evaluate(c =>
        c.getBoundingClientRect().top < document.querySelector("#desk").getBoundingClientRect().bottom));
    const target = await page.evaluate(() => {
        const entry = view.map.entries.find(e => e.placement.page === 48 && e.kind === "literal");
        const p = entry.placement;
        const box = document.querySelector('canvas[data-page="48"]').getBoundingClientRect();
        return {x: box.left + (p.left + p.right) * box.width / (2 * view.width),
            y: box.top + (p.top + p.bottom) * box.height / (2 * view.height), ...entry};
    });
    await page.mouse.click(target.x, target.y);
    assert.equal(await page.locator("#filename").innerText(), "introduction.yu");
    const bytes = Buffer.from(await source.inputValue());
    assert.equal(await source.evaluate(el => el.value.slice(el.selectionStart, el.selectionEnd)),
        bytes.subarray(target.source.start, target.source.end).toString());
    await jump(96);
    await input(original);
    await page.waitForFunction(() => builds === 6 && view.count === 2 && view.first === 0);
    assert.equal(await page.locator("canvas").count(), 2);

    // A stopped worker cannot serve more pages. The restarted worker
    // loads its own outlines and must not accept replies from its predecessor.
    const before = await page.evaluate(() => JSON.stringify([view.pages, view.map]));
    await page.evaluate(async () => {
        const run = document.querySelector("#run");
        document.body.setAttribute("data-reset", "");
        run.click();
        await new Promise(resolve => setTimeout(resolve, 0));
        if (run.textContent !== "停止") throw Error("expected a running worker");
        run.click();
    });
    assert.equal(await page.locator("#error").innerText(), "組版を停止");
    assert.equal(await page.evaluate(() => builds), 6);
    await page.locator("#run").click();
    await page.waitForFunction(() => builds === 7);
    assert.equal(await page.evaluate(() => JSON.stringify([view.pages, view.map])), before);
}

try {
    if (check) {
        assert.deepEqual(await run(candidate), await run(baseline));
        console.log("Every page matches the previous build");
    } else if (!baseline) await run(candidate);
    else {
        const samples = [];
        for (let i = 0; i <= pairs; ++i) {
            const pair = {};
            for (const key of i % 2 ? ["after", "before"] : ["before", "after"]) {
                pair[key] = await run(key === "before" ? baseline : candidate);
            }
            if (i) samples.push(pair);
        }
        console.log(JSON.stringify(samples));
    }
} finally {
    await browser.close();
}
