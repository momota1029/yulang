// One single-file paper per invocation, in the real Playground and Wasm worker.
// CHROMIUM=... node scripts/check-journal.mjs dist paper.yu --body OLD NEW --math OLD NEW
//   [--figure OLD NEW] [--lang en] [--pdf-dir OUT]
// Keep private text out of process arguments with --edits FILE (or --edits - for stdin)
// instead of the replacement flags. JSON: {"body":["a","b"],"math":["c","d"]}.
// Only the optional PDF directory receives manuscript content. Log no source, paths,
// browser exception text or anchors, even on a failed assertion.
import {existsSync, mkdirSync, readFileSync, statSync, writeFileSync} from "node:fs";
import {join, resolve} from "node:path";
import {pathToFileURL} from "node:url";
import {isDeepStrictEqual} from "node:util";
import {chromium} from "playwright-core";
import {preview} from "vite";

const started = performance.now();
let stage = "options", browser, server, page, browserError = false;
class CheckError extends Error {}
function check(ok, message) {
    if (!ok) throw new CheckError(message);
}

function options([build, paper, ...args]) {
    const usage = "expected BUILD PAPER --body OLD NEW --math OLD NEW [--figure OLD NEW] " +
        "[--lang ja|en] [--pdf-dir OUT] or --edits FILE in place of the replacements";
    check(build && paper, usage);
    const edits = new Map();
    let lang = "ja", pdfDir;
    while (args.length) {
        const option = args.shift();
        if (option === "--lang") lang = args.shift();
        else if (option === "--pdf-dir") {
            pdfDir = args.shift();
            check(pdfDir, usage);
        } else if (option === "--edits") {
            const path = args.shift();
            const parsed = JSON.parse(readFileSync(path === "-" ? 0 : path, "utf8"));
            for (const [kind, pair] of Object.entries(parsed)) edits.set(kind, pair);
        } else {
            check(["--body", "--math", "--figure"].includes(option), usage);
            edits.set(option.slice(2), [args.shift(), args.shift()]);
        }
    }
    check(["ja", "en"].includes(lang) && edits.has("body") && edits.has("math"), usage);
    const text = readFileSync(paper, "utf8").replace(/\r\n?/g, "\n");
    const cases = [];
    for (const [kind, pair] of edits) {
        check(["body", "math", "figure"].includes(kind) && Array.isArray(pair) && pair.length === 2
            && pair.every(s => typeof s === "string" && !s.includes("\r")), usage);
        const [before, after] = pair;
        const start = text.indexOf(before);
        check(before && start >= 0 && start === text.lastIndexOf(before) && before !== after,
            kind + " needs one unique anchor and a different replacement");
        cases.push({kind, before, after, start});
    }
    if (pdfDir) mkdirSync(pdfDir, {recursive: true, mode: 0o700});
    return {build, text, cases, lang, pdfDir};
}

async function open({build, text, lang}) {
    stage = "launch";
    let url = pathToFileURL(build).href;
    if (statSync(build).isDirectory()) {
        const root = existsSync(join(build, "yumark/yumark_preview_bg.wasm")) ? join(build, "yumark") : build;
        server = await preview({configFile: false, logLevel: "silent", build: {outDir: resolve(root)},
            preview: {host: "127.0.0.1", port: 0}});
        url = server.resolvedUrls.local[0] + "index.html";
    }
    browser = await chromium.launch({executablePath: process.env.CHROMIUM});
    page = await browser.newPage({viewport: {width: 1400, height: 920}, locale: lang === "ja" ? "ja-JP" : "en-US"});
    page.setDefaultTimeout(20000);
    page.on("pageerror", () => { browserError = true; });
    if (server) await page.context().route(/^https?:/, route =>
        new URL(route.request().url()).origin === new URL(url).origin ? route.continue() : route.abort());
    else await page.context().setOffline(true);
    await page.addInitScript(({text, lang}) => {
        if (window !== top) return;
        // The draft reader expects the four sample chapter slots even for a
        // standalone main.yu. Do not make any of their sample definitions available.
        const files = {"main.yu": text, "method.yu": "", "introduction.yu": "",
            "conclusion.yu": "", "experiment.yu": ""};
        localStorage.setItem("yumark:language", lang);
        localStorage.setItem("yumark:draft:1:" + (lang === "en" ? "en:" : "") + location.pathname,
            JSON.stringify({format: "yumark", version: 1, active: "main.yu", files}));
        const encode = new TextEncoder();
        const digest = async value => Array.from(new Uint8Array(await crypto.subtle.digest(
            "SHA-256", encode.encode(JSON.stringify(value)))));
        window.sheet = async ({width, height, first, pages, map}, i) => {
            if (i < first || i >= first + pages.length) throw Error();
            return {ink: await digest([width, height, pages[i - first]]),
                source: await digest([map.file, map.entries.filter(e => e.placement.page === i)])};
        };
        let input = 0, response, view, patch;
        window.Worker = class extends Worker {
            constructor(...args) {
                super(...args);
                this.addEventListener("message", ({data}) => {
                    if (data.frame && !data.scroll) {
                        response = performance.now();
                        patch = data.base !== undefined;
                    }
                });
            }
        };
        addEventListener("input", e => {
            if (e.target.id !== "source") return;
            input = performance.now();
            response = view = window.result = undefined;
        }, true);
        addEventListener("view", e => {
            view = performance.now();
            window.book = e.detail;
        });
        addEventListener("painted", ({detail: {frame}}) => {
            // "view" follows synchronous Canvas drawing. "painted" follows
            // the preview's two animation frames, not a measured display refresh.
            const {compile, execute, layout, reused, paragraphs, columns, count} = frame;
            window.audit?.push(frame);
            window.result = {count, reused, paragraphs, columns, patch, ms: {
                compile, execute, layout, inputToReply: response - input, replyToView: view - response,
                inputToView: view - input, inputToPainted: performance.now() - input,
            }};
        });
    }, {text, lang});
    stage = "opening paper";
    await page.goto(url + "?measure");
    const initial = await ready();
    await page.context().setOffline(true);
    check(await page.locator("#source").evaluate((e, text) => e.value === text, text), "wrong draft");
    return initial;
}

async function ready() {
    await page.waitForFunction(() => window.result || document.querySelector("#error")?.hidden === false);
    const result = await page.evaluate(() => document.querySelector("#error").hidden && window.result);
    check(result && !browserError, "preview error");
    check(result.count > 0 && Object.values(result.ms).every(t => Number.isFinite(t) && t >= 0),
        "missing pages or timing events");
    return result;
}

async function change(edit, undo, reset = false) {
    const replaced = await page.locator("#source").evaluate((el, {edit, undo, reset}) => {
        const {before, after, start} = edit;
        const end = start + (undo ? after : before).length;
        if (el.value.slice(start, end) !== (undo ? after : before)) return false;
        document.body.toggleAttribute("data-reset", reset);
        el.focus();
        el.setRangeText(undo ? before : after, start, end, "end");
        el.dispatchEvent(new InputEvent("input", {bubbles: true}));
        return true;
    }, {edit, undo, reset});
    check(replaced, "edit out of sync");
    const result = await ready();
    check(!reset || (!result.reused && !result.patch), "reset did not rebuild");
    return result;
}

// The preview sends a sliding window of pages. Walk it outside timing and
// compare both drawing commands and UTF-8 source locations for every page.
async function inspectBook() {
    return page.evaluate(async () => {
        const sheets = [];
        while (sheets.length < book.count) {
            const i = sheets.length;
            if (i < book.first || i >= book.first + book.pages.length) {
                const stride = (document.querySelector("#paper").getBoundingClientRect().height - 24) / book.count;
                await new Promise((resolve, reject) => {
                    const timeout = setTimeout(reject, 5000);
                    addEventListener("view", () => { clearTimeout(timeout); resolve(); }, {once: true});
                    document.querySelector("#desk").scrollTop = (i + .1) * stride;
                });
                continue;
            }
            const canvas = document.querySelector('canvas[data-page="' + i + '"]');
            if (!canvas?.width || !canvas.height) throw Error();
            sheets.push(await window.sheet(book, i));
        }
        return sheets;
    });
}

async function focusSheet(i) {
    await page.evaluate(i => {
        const stride = (document.querySelector("#paper").getBoundingClientRect().height - 24) / book.count;
        document.querySelector("#desk").scrollTop = (i + .1) * stride;
    }, i);
    await page.waitForFunction(i => {
        const canvas = document.querySelector('canvas[data-page="' + i + '"]');
        const desk = document.querySelector("#desk").getBoundingClientRect();
        return canvas && canvas.getBoundingClientRect().top < desk.bottom && canvas.getBoundingClientRect().bottom > desk.top;
    }, i);
}

// Export the acknowledged revision through the same PDF button as the user.
// Exports, comparisons and optional writes never contribute to the edit timers.
async function pdf(dir, name) {
    await page.locator("#pdf").click();
    await page.waitForFunction(() => document.querySelector("#document").open || !document.querySelector("#error").hidden);
    const result = await page.evaluate(async save => {
        if (!document.querySelector("#document").open) return;
        const blob = await (await fetch(document.querySelector("#download").href)).blob();
        const hash = Array.from(new Uint8Array(await crypto.subtle.digest("SHA-256", await blob.arrayBuffer())));
        const content = save && await new Promise((resolve, reject) => {
            const reader = new FileReader();
            reader.onload = () => resolve(reader.result.split(",")[1]);
            reader.onerror = reject;
            reader.readAsDataURL(blob);
        });
        document.querySelector("#close").click();
        return {hash, content};
    }, Boolean(dir));
    check(result, "PDF export failed");
    if (dir) writeFileSync(join(dir, name + ".pdf"), Buffer.from(result.content, "base64"), {flag: "wx", mode: 0o600});
    return result.hash;
}

function summary(samples) {
    const range = data => {
        const [min, median, max] = data.sort((a, b) => a - b);
        return {median, min, max};
    };
    const values = key => samples.map(row => row[key]);
    return {ms: Object.fromEntries(Object.keys(samples[0].ms).map(key =>
        [key, range(samples.map(s => s.ms[key]))])),
        compiledCodeReused: values("reused").filter(Boolean).length,
        patches: values("patch").filter(Boolean).length,
        reusedParagraphs: range(values("paragraphs")), reusedColumns: range(values("columns"))};
}

async function run({cases, text, lang, pdfDir, build}) {
    const initial = await open({build, text, lang});
    const original = await inspectBook();
    const file = await pdf(pdfDir, "original");
    const edits = {};
    for (const edit of cases) {
        const {kind} = edit;
        stage = kind + " fresh";
        await change(edit, false, true);
        const fresh = await inspectBook();
        const exported = await pdf(pdfDir, kind);
        check(!isDeepStrictEqual(exported, file), "unchanged PDF");
        // A parameter in the preamble may affect a figure anywhere in the paper.
        const changed = fresh.flatMap(({ink}, i) =>
            original[i] && !isDeepStrictEqual(ink, original[i].ink) ? [i] : []);
        check(changed.length, "no changed page in common");
        const distance = i => Math.abs(i - (original.length - 1) / 2);
        const target = changed.sort((a, b) => distance(a) - distance(b))[0];
        await change(edit, true, true);
        await focusSheet(target);

        // Keep just the eight immutable viewport frames until the last undo.
        // Scrolling first could hide a faulty incremental patch by fetching
        // that page again. Hash the frames only once all timers have stopped.
        await page.evaluate(() => { window.audit = []; });
        const samples = [], undos = [];
        for (let i = 0; i <= 3; i++) {
            stage = kind + (i ? " sample" : " warmup");
            const changed = await change(edit, false);
            const restored = await change(edit, true);
            check(changed.count === fresh.length && restored.count === original.length, "inconsistent page count");
            if (i) { samples.push(changed); undos.push(restored); }
        }
        const views = await page.evaluate(i => {
            const frames = window.audit;
            delete window.audit;
            return Promise.all(frames.map(frame => window.sheet(frame, i)));
        }, target);
        check(views.length === 8 && views.every((sheet, i) =>
            isDeepStrictEqual(sheet, (i % 2 ? original : fresh)[target])), "visible patch mismatch");
        edits[kind] = {viewingPage: target + 1, pages: fresh.length, edit: summary(samples), undo: summary(undos)};

        for (const undo of [false, true]) {
            stage = kind + (undo ? " restore" : " incremental");
            await focusSheet(target);
            await change(edit, undo);
            check(isDeepStrictEqual(await inspectBook(), undo ? original : fresh), "commands or source map mismatch");
            check(isDeepStrictEqual(await pdf(), undo ? file : exported), "PDF mismatch");
        }
    }
    check(!browserError, "browser error");
    check(await page.locator("#source").evaluate((e, text) => e.value === text, text), "undo changed text");
    return {browser: browser.version(), lang, bytes: Buffer.byteLength(text), pages: initial.count,
        warmups: 1, measured: 3, navigationToPaintedMs: initial.ms.inputToPainted, edits,
        checked: ["each edited viewport", "all page commands", "all source maps", "PDF bytes"]};
}

try {
    const report = await run(options(process.argv.slice(2)));
    console.log(JSON.stringify({...report, wallSeconds: (performance.now() - started) / 1000},
        (_, x) => typeof x === "number" ? Math.round(x * 100) / 100 : x, 2));
} catch (e) {
    console.error("journal check failed at " + stage + (e instanceof CheckError ? ": " + e.message : ""));
    process.exitCode = 1;
} finally {
    await browser?.close();
    await server?.close();
}
