// Compare the interactive paper with a fresh --html export of each state.
import assert from "node:assert/strict";
import {execFileSync} from "node:child_process";
import {mkdtempSync, readFileSync, rmSync, writeFileSync} from "node:fs";
import {createRequire} from "node:module";
import {join, resolve} from "node:path";
import {fileURLToPath, pathToFileURL} from "node:url";
import {compose} from "./compose.mjs";

const root = fileURLToPath(new URL("../../../../", import.meta.url));
const {chromium} = createRequire(join(root, "web/playground/package.json"))("playwright-core");
const bin = process.platform === "win32" ? "math_pdf.exe" : "math_pdf";
const renderer = resolve(process.env.MATH_PDF ||
    join(process.env.CARGO_TARGET_DIR || join(root, "target"), "release/examples", bin));
const [out] = process.argv.slice(2);
assert.ok(out, "usage: node check.mjs DIRECTORY");
const env = {...process.env};
if (env.YUMARK_FONTS) env.YUMARK_FONTS = resolve(env.YUMARK_FONTS);
const browser = await chromium.launch({executablePath: process.env.CHROMIUM});
const dir = mkdtempSync(join(resolve(out), ".yumark-paper-"));
try {
    await check("main.yu", "article.html", [2, 10, 100, 1000]);
    await check("panel.yu", "panel.html", [2, 10, 100, 1000]);
    await check("area.yu", "area.html", [2, 4, 8, 16]);
} finally {
    await browser.close();
    rmSync(dir, {recursive: true, force: true});
}

async function check(manuscript, filename, values) {
    const file = join(out, filename);
    const source = fileURLToPath(new URL(manuscript, import.meta.url));
    const labels = values.map(n => "n = " + n);
    const paths = labels.map((label, i) => {
        const page = join(dir, i + ".html");
        writeFileSync(join(dir, "yumark-choice.txt"), label);
        execFileSync(renderer, ["--html", source, page], {cwd: dir, env, stdio: "inherit"});
        return page;
    });
    const originals = paths.map(path => readFileSync(path, "utf8"));
    const result = readFileSync(file, "utf8");
    assert.ok(result === compose(originals, labels), "stale " + file);
    assert.throws(() => compose([originals[0], originals[0]], ["a", "b"]), /No content varies/);
    assert.throws(() => compose([originals[0], originals[1].replace("<body>\n", "<body>\n<p>extra</p>")],
        ["a", "b"]), /enclosing layout/);
    assert.throws(() => compose([originals[0], originals[1].replace("data-source='", "data-source='9")],
        ["a", "b"]), /enclosing layout/);
    assert.ok(!compose([originals[0]], []).includes("<script>"));
    assert.ok(!compose(originals.slice(0, 2), ["$&", "</button><b>"]).includes("<b>"));
    const withCell = text => originals[0].replace("</body>",
        "<math display='block' class='rhs'>" + text + "</math></body>");
    assert.ok(compose([withCell("<mrow></mrow>")], []).includes("<mrow></mrow></math>"));
    assert.throws(() => compose([withCell("<mi>x</mi>")], []), /no typeset SVG/);
    const live = await browser.newPage({locale: "ja-JP"});
    const plain = await browser.newPage({javaScriptEnabled: false, locale: "ja-JP"});
    const ref = await browser.newPage({javaScriptEnabled: false, locale: "ja-JP"});
    const errors = [];
    for (const page of [live, plain, ref]) {
        page.setDefaultTimeout(12000);
        page.on("pageerror", e => errors.push(String(e)));
        page.on("request", request => {
            if (request.resourceType() !== "document") errors.push(request.url());
        });
        await page.context().setOffline(true);
    }
    await live.goto(pathToFileURL(file).href);
    await plain.goto(pathToFileURL(file).href);
    await ref.goto(pathToFileURL(paths[0]).href);
    assert.equal(await plain.getByRole("button").count(), 0);
    const first = await live.locator("[data-formula]").first().elementHandle();
    const picture = page => page.screenshot({fullPage: true, animations: "disabled"});
    assert.ok((await picture(plain)).equals(await picture(ref)), "script-free first page");
    for (const width of [960, 375, 320]) {
        const viewport = {width, height: 800};
        await ref.setViewportSize(viewport);
        await live.setViewportSize(viewport);
        for (const i of [3, 1, 0, 2]) {
            const button = live.getByRole("button", {name: labels[i], exact: true});
            await button.click();
            assert.equal(await button.getAttribute("aria-pressed"), "true");
            assert.equal(await live.locator("button[aria-pressed=true]").count(), 1);
            assert.ok(await first.evaluate(el => el.isConnected), "unaffected cell was replaced");
            assert.ok(await live.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
            const n = values[i];
            const fractions = await live.locator(".equations").last().locator(".rhs").evaluateAll(
                cells => cells.flatMap(cell => [...cell.querySelectorAll("mfrac")].slice(-1)
                    .map(f => Array.from(f.children, child => Number(child.textContent)))));
            if (manuscript === "area.yu") {
                assert.deepEqual(fractions, [[n - 1, 2 * n], [n + 1, 2 * n], [1, n]]);
                assert.equal(await live.locator("svg[data-source] path").count(), 2 * n + 1);
                assert.ok((await live.locator("body").innerText()).includes("底辺を" + n + "等分"));
            } else {
                assert.deepEqual(fractions, [[1, n + 1], [n, n + 1], [1, n + 1]]);
            }
            await ref.goto(pathToFileURL(paths[i]).href);
            // Compare the entire page with just the additional controls hidden.
            const rule = await live.addStyleTag({content: "[data-choices]{display:none!important}"});
            assert.ok((await picture(live)).equals(await picture(ref)), labels[i] + " at " + width);
            await rule.evaluate(el => el.remove());
        }
    }
    for (const page of [ref, live]) {
        await page.setViewportSize({width: 720, height: 1024});
        await page.emulateMedia({media: "print"});
    }
    assert.ok((await picture(live)).equals(await picture(ref)), "print layout");
    // The range can start in the middle. Its static print and screen
    // edition must agree, even if the compressed alternatives never load.
    const range = join(dir, "range.html");
    writeFileSync(range, compose(originals, labels, labels[1]));
    for (const page of [live, ref, plain]) {
        await page.emulateMedia({media: "screen"});
        await page.setViewportSize({width: 320, height: 800});
    }
    await plain.goto(pathToFileURL(range).href);
    await ref.goto(pathToFileURL(paths[1]).href);
    assert.ok((await picture(plain)).equals(await picture(ref)), "script-free slider");
    await live.goto(pathToFileURL(range).href);
    const input = live.getByRole("slider");
    assert.equal(await input.inputValue(), "1");
    assert.ok(await live.locator("[data-choices]").evaluate(bar => bar.offsetHeight < 40),
        "slider and label should fit on one line");
    assert.equal(await live.locator("template").count(), 0);
    for (const i of [3, 0, 1, 2]) {
        // Several inputs in the same task exercise the initial async unpack.
        await input.evaluate((el, index) => {
            for (const n of [1, 0, 2, index]) {
                el.value = n;
                el.dispatchEvent(new Event("input", {bubbles: true}));
            }
        }, i);
        await live.waitForFunction(label => document.querySelector("output").value === label, labels[i]);
        assert.equal(await input.getAttribute("aria-valuetext"), labels[i]);
        await ref.goto(pathToFileURL(paths[i]).href);
        const rule = await live.addStyleTag({content: "[data-choices]{display:none!important}"});
        assert.ok((await picture(live)).equals(await picture(ref)), "slider " + labels[i]);
        await rule.evaluate(el => el.remove());
    }
    assert.deepEqual(errors, []);
    for (const page of [ref, live, plain]) await page.close();
    console.log(filename, "matches math_pdf --html for every choice at three widths, print and no-JS.");
}
