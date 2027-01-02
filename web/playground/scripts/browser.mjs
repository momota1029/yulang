// Serve the production bundle on loopback for one browser session.
import assert from "node:assert/strict";
import { chromium } from "playwright-core";
import { preview } from "vite";
import { checkRepl } from "./repl.mjs";
import { checkDrafts } from "./drafts.mjs";

const server = await preview({preview: {host: "127.0.0.1", port: 0}});
let browser;
try {
    browser = await chromium.launch({executablePath: process.env.CHROMIUM});
    const page = await browser.newPage({locale: "en-US"});
    page.setDefaultTimeout(10_000);
    const errors = [];
    page.on("pageerror", e => errors.push(String(e)));
    await page.goto(server.resolvedUrls.local[0]);
    const source = page.locator("#source");
    const result = page.locator("#result");
    const button = page.locator("#run-button");
    const ready = () => page.waitForFunction(() => {
        const result = document.querySelector("#result");
        return result && result.textContent && !result.hasAttribute("aria-busy");
    });
    await ready();
    const tour = [
        "25",
        "[(3, 4, 5), (5, 12, 13), (6, 8, 10), (9, 12, 15)]",
        "every left dominated",
        "[[ok] hello, [err 404], ...]",
        "[111, 11, 101, 1, 110, 10, 100, 0]",
    ].join("\n");
    assert.ok((await result.textContent()).startsWith(tour));
    const firstTour = await result.textContent();
    // A new deployment may have removed the assets referenced by this tab.
    // The first REPL command and a restarted session both use the loaded build.
    await page.context().setOffline(true);
    await page.locator("#repl-tab").click();
    for (const [expression, value] of [["1", "1"], ["1 + 1", "2"]]) {
        await page.locator("#repl-input").fill(expression);
        await page.locator("#repl-input").press("Enter");
        await page.locator('#repl-form[aria-busy="false"]').waitFor();
        assert.deepEqual(await page.locator("#repl-log .repl-value").allTextContents(), [value]);
        await page.locator("#repl-reset").click();
    }
    await page.locator("#result-tab").click();
    await page.context().setOffline(false);
    const again = page.waitForEvent("console", message =>
        message.type() === "debug" && message.text().startsWith("Yuami "));
    await button.click();
    await ready();
    const timings = await (await again).args()[1].jsonValue();
    assert.equal(timings.cached, true);
    assert.equal(timings.replayed, true);
    assert.equal(await result.textContent(), firstTour);
    await checkDrafts(page, ready);
    const examples = page.locator(".example-button");
    // The editor uses the same small edits as the native examples. In the
    // tour there are three upper bounds of 15, only the third should change.
    for (const [name, prefix, before, after, initial, changed] of [
        ["Tour", "b..", "15", "10", tour, tour.replace("(5, 12, 13), ", "").replace(", (9, 12, 15)", "")],
        ["Two Dice", "total = ", "7", "12", "[(1, 6), (2, 5), (3, 4), (4, 3), (5, 2), (6, 1)]", "[(6, 6)]"],
        ["Calls with a Colon", "n = ", "2", "4", "7\n10", "11\n14"],
    ]) {
        await page.getByRole("button", {name, exact: true}).click();
        await ready();
        assert.equal(await result.textContent(), initial);
        const original = await source.inputValue();
        await page.getByRole("button", {name: "Run with " + after, exact: true}).click();
        await ready();
        assert.equal(await source.evaluate(e => e.value.slice(e.selectionStart, e.selectionEnd)), after);
        assert.ok(await page.locator("#first-edit").isHidden());
        assert.equal(await source.inputValue(), original.replace(prefix + before, prefix + after));
        assert.equal(await result.textContent(), changed);
        page.once("dialog", dialog => dialog.accept());
        await page.locator("#restore-example").click();
        await ready();
        assert.equal(await source.inputValue(), original);
        assert.equal(await result.textContent(), initial);
    }
    await page.locator('[data-language-choice="ja"]').click();
    await page.getByRole("button", {name: "4 で実行", exact: true}).click();
    await ready();
    assert.equal(await result.textContent(), "11\n14");
    page.once("dialog", dialog => dialog.accept());
    await page.locator("#restore-example").click();
    await ready();
    await page.locator('[data-language-choice="en"]').click();
    await page.getByRole("button", {name: "String Match", exact: true}).click();
    await ready();
    assert.ok(await page.locator("#first-edit").isHidden());
    const rejected = new Map([
        ["Type Mismatch", "InconsistentTypes"],
        ["Parameter Provenance", "InconsistentTypes"],
        ["Tuple Arity", "Arity"],
    ]);
    const count = await examples.count();
    assert.ok(count >= 19);
    for (let i = 0; i < count; i++) {
        const choice = examples.nth(i);
        const name = await choice.textContent();
        await choice.click();
        await ready();
        const actual = await result.textContent();
        if (name === "String Match") assert.ok(actual.startsWith("GET color\nSET color = deep-blue\nuser alice\nunknown"), actual);
        if (name === "Config") assert.ok(actual.startsWith("(port, just 8080)\n(service, just \"api\")"), actual);
        assert.equal(await result.evaluate(e => e.classList.contains("is-error")),
            rejected.has(name), name + " → " + actual);
        if (rejected.has(name)) {
            assert.ok(actual.includes(rejected.get(name)), name);
            assert.equal(await page.locator(".diagnostic-source-range").count(), 1, name);
            rejected.delete(name);
        }
        if (name === "Nondet List" || name === "Nondet List (explicit)") {
            assert.ok(actual.startsWith("[5, 6, 7, 6, 7, 8, 7, 8, 9]"));
        }
        if (name === "First Answer (diagonal search)") assert.ok(actual.startsWith("(3, 4, 5)"));
        if (name === "Nondet Once") assert.ok(actual.startsWith("just (3, 4, 5)"), actual);
        if (name === "Collecting a Log") assert.ok(actual.endsWith('(9, "3\\n6\\n")'), actual);
        if (name === "All Paths") assert.match(actual, /\[11, 12, 21, 22\]\n66/);
        if (name === "Types") {
            assert.equal(await page.locator("#types").textContent(),
                "id: 'a -> 'a\nanswer: int\nname: str\npair: (int, str)");
        }
    }
    assert.equal(rejected.size, 0);
    await page.locator('[data-language-choice="ja"]').click();
    await page.locator('[data-theme-choice="dark"]').click();
    await page.locator("#example-search").fill("PCAtools");
    assert.deepEqual(await examples.allTextContents(), ["欠損補完と主成分分析"]);
    await examples.first().click();
    await ready();
    assert.equal(await result.textContent(), [
        "[1.0, 4.0]",
        "[80.0, 20.0]",
        "[E, F, G]",
        "[[5.0, 3.0], [0.0, 1.0], [-1.0, 0.0]]",
    ].join("\n"));
    assert.equal(await page.locator("#types").textContent(), "(表示できる公開型なし)");
    await page.locator("#example-search").fill("名前付き");
    assert.equal(await examples.count(), 1);
    await examples.first().click();
    await ready();
    assert.match(await result.textContent(), /^1\n9\n12/);
    await source.fill("// 日本語 🦋\nstruct point {x:int,y:int}\nmy p = point {x:1,y:2}\nsay p");
    await source.press("Control+Enter");
    await ready();
    assert.equal(await page.locator(".diagnostic-source-range").textContent(), "p");
    assert.match(await result.textContent(), /impl Display point/);
    await source.fill("// 日本語 🦋\nbad_name");
    await source.press("Control+Enter");
    await ready();
    assert.equal(await page.locator(".diagnostic-source-range").textContent(), "bad_name");
    assert.equal(await result.locator(".diagnostic-related").count(), 0);
    const unfinished = '// 和文 🦋\nsay ("猫" + "犬"';
    await source.fill(unfinished);
    await source.press("Control+Enter");
    await ready();
    assert.ok((await result.textContent()).includes("expected `)`"));
    assert.equal(await result.locator(".missing").count(), 1);
    const location = result.getByRole("button", {name: "エディタの 2 行 15 列に移動"});
    await location.press("Enter");
    assert.ok(await source.evaluate(e => e === document.activeElement));
    assert.deepEqual(await source.evaluate(e => [e.selectionStart, e.selectionEnd]),
        [unfinished.length, unfinished.length]);
    await page.keyboard.insertText(")");
    await source.press("Control+Enter");
    await ready();
    assert.equal(await result.textContent(), "猫犬");
    assert.equal(await result.locator(".diagnostic-source-frame").count(), 0);
    await source.fill("say [1, 2\n");
    await source.press("Control+Enter");
    await ready();
    assert.ok((await result.textContent()).includes("expected `]`"));
    assert.deepEqual(await result.locator(".diagnostic-source-text").allTextContents(), ["say [1, 2", ""]);
    await result.locator(".diagnostic-source-frame").click();
    assert.equal(await source.evaluate(e => e.selectionStart), "say [1, 2\n".length);
    await source.fill("// 日本語 🦋\nmy x: int = true");
    await source.press("Control+Enter");
    await ready();
    const origins = result.locator(".diagnostic-related-message");
    assert.deepEqual(await origins.allTextContents(), ["必要な型 int", "実際の型 bool"]);
    assert.deepEqual(await result.locator(".diagnostic-related-range").allTextContents(), ["int", "true"]);
    assert.deepEqual(await result.locator(".diagnostic-related .diagnostic-source-gutter").allTextContents(), ["2", "2"]);
    await page.locator('[data-language-choice="en"]').click();
    assert.deepEqual(await origins.allTextContents(), ["Expected int", "Actual bool"]);
    await result.locator(".diagnostic-related-range").last().click();
    assert.equal(await source.evaluate(e => e.value.slice(e.selectionStart, e.selectionEnd)), "true");
    // The ordinary checker rejects a missing member before a dormant
    // function is invoked. The source range is the established family site.
    const operation = "act ask:\n    our get: () -> int\nour f()=ask::get()\nsay 1";
    await source.fill(operation);
    await source.press("Control+Enter");
    await ready();
    assert.equal(await result.textContent(), "1");
    assert.equal(await page.locator("#types").textContent(), "f: () -> [ask] int");
    await source.fill(operation.replace("get()", "missing()"));
    await source.press("Control+Enter");
    await ready();
    assert.equal(await result.evaluate(e => e.classList.contains("is-error")), true);
    assert.match(await result.textContent(), /Unknown\("missing"\)/);
    assert.equal(await result.locator(".diagnostic-source-range").textContent(), "ask");
    await source.fill(operation);
    await source.press("Control+Enter");
    await ready();
    assert.equal(await result.textContent(), "1");
    // An unused declaration still has written field types. Repairing
    // its type name restores the ordinary image and its output.
    const field = "// 日本語 🦋\nstruct s {x:list int}\nsay 1";
    await source.fill(field);
    await source.press("Control+Enter");
    await ready();
    assert.equal(await result.textContent(), "1");
    await source.fill(field.replace("list int", "list missing"));
    await source.press("Control+Enter");
    await ready();
    assert.equal(await result.evaluate(e => e.classList.contains("is-error")), true);
    assert.match(await result.textContent(), /Unknown\("missing"\)/);
    assert.equal(await result.locator(".diagnostic-source-range").textContent(), "missing");
    await source.fill(field);
    await source.press("Control+Enter");
    await ready();
    assert.equal(await result.textContent(), "1");
    // A type alias may be used in annotations, but never creates a
    // constructor namespace, even in an unused function.
    const alias = "enum e:\n    c\ntype te=e\nour f()=e::c\nsay 1";
    await source.fill(alias);
    await source.press("Control+Enter");
    await ready();
    assert.equal(await result.textContent(), "1");
    await source.fill(alias.replace("e::c", "te::c"));
    await source.press("Control+Enter");
    await ready();
    assert.equal(await result.evaluate(e => e.classList.contains("is-error")), true);
    assert.match(await result.textContent(), /Unknown\("te"\)/);
    assert.equal(await result.locator(".diagnostic-source-range").textContent(), "te");
    await source.fill(alias);
    await source.press("Control+Enter");
    await ready();
    assert.equal(await result.textContent(), "1");
    await page.locator('[data-language-choice="ja"]').click();
    // The member's declaration order is visible in both the type pane
    // and the evaluation; indexed access is not a type-argument lookup.
    await source.fill(`struct pair 'a 'b ('a, 'b)
our select(x: pair int str) = x.1
select (pair(7, "selected"))`);
    await button.click();
    await ready();
    assert.equal(await result.evaluate(e => e.classList.contains("is-error")), false);
    assert.match(await page.locator("#types").textContent(), /^select: pair\(int, str\) -> str$/m);
    assert.match(await result.textContent(), /"selected"$/);
    await source.fill(`struct poly('a -> 'a)
our demo(p: poly) =
    my selected = p.0
    my first: int = selected 1
    my second: str = selected "one"
    (first, second)
demo (poly(\\x -> x))`);
    await button.click();
    await ready();
    assert.equal(await result.evaluate(e => e.classList.contains("is-error")), false);
    assert.match(await page.locator("#types").textContent(), /^demo: poly -> \(int, str\)$/m);
    assert.match(await result.textContent(), /\(1, "one"\)$/);
    await source.fill(`struct single(int)
single(7).1`);
    await button.click();
    await ready();
    assert.equal(await result.evaluate(e => e.classList.contains("is-error")), true);
    assert.equal(await result.locator(".diagnostic-source-range").textContent(), ".1");
    // Both list alternatives miss on the empty input. The fallback
    // must run without reading the skipped rest projections.
    const listAlternatives = "pub f(xs:list int)=case xs: [1,..rs] | [..rs,2]->rs,_->[]\nsay: f []";
    await source.fill(listAlternatives);
    await button.click();
    await ready();
    assert.equal(await result.evaluate(e => e.classList.contains("is-error")), false);
    assert.equal(await result.textContent(), "[]");
    await source.fill(listAlternatives.replace("say: f []", "say: f [1,3]"));
    await button.click();
    await ready();
    assert.equal(await result.evaluate(e => e.classList.contains("is-error")), false);
    assert.equal(await result.textContent(), "[3]");
    await source.fill(listAlternatives);
    await button.click();
    await ready();
    assert.equal(await result.evaluate(e => e.classList.contains("is-error")), false);
    assert.equal(await result.textContent(), "[]");
    // A rest annotation requires the original invariant element type.
    const listRest = "pub f(xs:list int)=case xs: [..rs:list int]->rs\nsay: f [3,4]";
    await source.fill(listRest);
    await source.press("Control+Enter");
    await ready();
    assert.equal(await result.textContent(), "[3, 4]");
    await source.fill("pub f(xs:list int)=case xs: [..rs:list float]->rs\nsay 3");
    await source.press("Control+Enter");
    await ready();
    assert.equal(await result.evaluate(e => e.classList.contains("is-error")), true);
    assert.match(await result.textContent(), /InconsistentTypes|type mismatch/);
    await source.fill(listRest);
    await source.press("Control+Enter");
    await ready();
    assert.equal(await result.textContent(), "[3, 4]");
    // Both standard paths denote the installed prelude reference.
    await source.fill(`pub read (r: std::control::var::ref _ str) = r.get()
read (ref {run: \\f -> {f "wasm"; ()}})`);
    await button.click();
    await ready();
    assert.equal(await result.evaluate(e => e.classList.contains("is-error")), false);
    assert.equal(await page.locator("#types").textContent(), "read: ref 'e str -> ['e] str");
    assert.match(await result.textContent(), /"wasm"$/);
    // Initializers preceding a named recursive callback run in the caller.
    await source.fill(String.raw`pub go(n: int, f: () -> int): int = if n == 0: f() else:
    my first = { say: n; n }
    my second = { say: first + 10; first }
    my wrap() = f() * 10 + n
    go(n - 1, wrap)
go(3, \() -> 7)`);
    await button.click();
    await ready();
    assert.equal(await result.evaluate(e => e.classList.contains("is-error")), false);
    assert.equal(await page.locator("#types").textContent(), "go: int -> (() -> ['e] int) -> ['e, out] int");
    assert.match(await result.textContent(), /^3\n13\n2\n12\n1\n11\n(?:評価: )?7321$/);
    await source.fill(String.raw`pub go(n: int, f: () -> int): int = if n == 0: f() else:
    my saved = n
    go(n - 1, \() -> f() * 10 + saved)
go(3, \() -> 7)`);
    await button.click();
    await ready();
    assert.equal(await result.evaluate(e => e.classList.contains("is-error")), false);
    assert.equal(await page.locator("#types").textContent(), "go: int -> (() -> ['e] int) -> ['e] int");
    assert.equal(await result.textContent(), "評価: 7321");
    await source.fill(String.raw`pub go(n: int, f: () -> int): int = if n == 0: f() else:
    my saved = { say: n; n + 1 }
    go(n - 1, \() -> f() * 10 + saved)
go(3, \() -> 7)`);
    await button.click();
    await ready();
    assert.equal(await result.evaluate(e => e.classList.contains("is-error")), false);
    assert.equal(await page.locator("#types").textContent(), "go: int -> (() -> ['e] int) -> ['e, out] int");
    assert.match(await result.textContent(), /^3\n2\n1\n(?:評価: )?7432$/);

    await source.fill(`pub pick(n: int) = sub:
    (return ([[7, 8], [n], [9]]), {say 99; 9})
(pick 0, pick 2)`);
    await button.click();
    await ready();
    assert.equal(await result.evaluate(e => e.classList.contains("is-error")), false);
    assert.equal(await page.locator("#types").textContent(), "pick: int -> [out] array (array int)");
    assert.equal(await result.textContent(), "評価: ([[7, 8], [0], [9]], [[7, 8], [2], [9]])");
    await source.fill(`pub pick(n: int) = sub:
    (return (if n == 0: [1] else: [2, 3]), {say 99; 9})
(pick 0, pick 2)`);
    await button.click();
    await ready();
    assert.equal(await result.evaluate(e => e.classList.contains("is-error")), false);
    assert.equal(await page.locator("#types").textContent(), "pick: int -> [out] array int");
    assert.equal(await result.textContent(), "評価: ([1], [2, 3])");
    await source.fill(`pub collect(flag:bool): array int = [0, ..(if flag: (1..<3) else: (4..<4)), 9]
(collect true, collect false)`);
    await button.click();
    await ready();
    assert.equal(await result.evaluate(e => e.classList.contains("is-error")), false);
    assert.equal(await page.locator("#types").textContent(), "collect: bool -> array int");
    assert.equal(await result.textContent(), "評価: ([0, 1, 2, 9], [0, 9])");
    await source.fill("for i in 1..1000000000:\n    i + 1");
    await button.click();
    await page.getByRole("button", {name: "停止", exact: true}).click();
    await source.fill("21 * 2");
    await button.click();
    await ready();
    assert.equal(await result.textContent(), "評価: 42");
    const editor = page.locator("#editor-highlight-content[data-analyzed]");
    const members = 'my xs = [{name:"和🦋",}]\nsay: xs.map(\\.name).join(" ")';
    await source.fill(members);
    await editor.locator(".tok-method").filter({hasText:"join"}).waitFor();
    assert.equal(await editor.textContent(), members);
    assert.deepEqual(await editor.locator(".tok-method").allTextContents(), ["map","join"]);
    assert.deepEqual(await editor.locator(".tok-property").allTextContents(), ["name","name"]);
    const ink = node => node.first().evaluate(e => getComputedStyle(e).color);
    assert.notEqual(await ink(editor.locator(".tok-method")), await ink(editor.locator(".tok-property")));
    // Observe the very next frame, before the debounced worker request.
    const refs = '// 和文 🦋\nmy $合計 = 1\n&合計 = $合計 + 1\nsay "$literal"';
    const first = await source.evaluate(async (input, value) => {
        input.value = value;
        input.dispatchEvent(new Event("input", {bubbles:true}));
        await new Promise(resolve => requestAnimationFrame(resolve));
        const layer = document.querySelector("#editor-highlight-content");
        return [layer.hasAttribute("data-analyzed"), layer.textContent,
            ...Array.from(layer.querySelectorAll(".tok-sigil"), n => n.textContent)];
    }, refs);
    assert.deepEqual(first, [false, refs, "$", "&", "$"]);
    await editor.waitFor();
    assert.equal(await editor.textContent(), refs);
    assert.deepEqual(await editor.locator(".tok-sigil").allTextContents(), ["$", "&", "$"]);
    const accent = await ink(editor.locator(".tok-sigil"));
    assert.notEqual(accent, await ink(editor.locator(".tok-variable")));
    assert.notEqual(accent, await ink(editor.locator(".tok-operator")));
    await source.evaluate((e,at) => e.setSelectionRange(at,at), refs.lastIndexOf("$合計")+1);
    await source.press("F12");
    assert.equal(await source.evaluate(e=>e.value.slice(e.selectionStart,e.selectionEnd)), "$合計");
    const snippet = "// 和文 🦋\nmy increment(n: int) = n + 1\nsay (increment 2)";
    await source.fill(snippet);
    await editor.waitFor();
    assert.equal(await editor.textContent(), snippet);
    assert.equal(await editor.locator(".tok-parameter").count(), 2);
    assert.equal(await editor.locator(".tok-function").getByText("increment").count(), 2);
    await source.evaluate((e,at)=>e.setSelectionRange(at,at),snippet.lastIndexOf("increment")+1);
    await page.locator("#inspection").filter({hasText:"increment: int"}).waitFor();
    await source.press("F12");
    assert.deepEqual(await source.evaluate(e=>[e.selectionStart,e.selectionEnd]),
        [snippet.indexOf("increment"),snippet.indexOf("increment")+9]);
    await source.fill(snippet.split("say")[0]+"incr");
    await source.press("Control+Space");
    await page.locator("#suggestions button").filter({hasText:"increment"}).waitFor();
    await source.press("Enter");
    assert.equal(await source.inputValue(),snippet.split("say")[0]+"increment");
    const words = 'say "和🦋".';
    await source.fill(words+"trim");
    await page.locator("#inspection").filter({hasText:"trim: str"}).waitFor();
    await source.fill(words+"repe");
    await source.press("Control+Space");
    await page.locator("#suggestions button").filter({hasText:"repeat  ·  int -> str"}).waitFor();
    await source.press("Enter");
    assert.equal(await source.inputValue(),words+"repeat");
    const nested = "// 和文 🦋\nmod child:\n    my hidden = 0\n    our value = 2\nmy unrelated = 3\nsay child::";
    for (const partial of ["", "va"]) {
        await source.fill(nested+partial);
        await source.press("Control+Space");
        const names = page.locator("#suggestions button");
        await names.first().waitFor();
        assert.deepEqual(await names.allTextContents(),["value"]);
        await source.press("Tab");
        assert.equal(await source.inputValue(),nested+"value");
        await editor.waitFor();
        assert.equal(await editor.locator(".issue").count(),0);
    }
    await source.evaluate((e,i)=>e.setSelectionRange(i,i),nested.length+2);
    await source.press("Control+Space");
    await page.locator("#suggestions button").filter({hasText:"value"}).waitFor();
    await source.press("Enter");
    assert.equal(await source.inputValue(),nested+"value");
    const commands = "mod a:\n    pub headline d = d\nuse a::headline as caption\n...\n和文🦋";
    for (const lead of ["\\", "[本文]:"]) {
        const start = commands + lead;
        await source.fill(start + "capt;続き");
        await source.evaluate((e,i)=>e.setSelectionRange(i,i),start.length+4);
        await source.press("Control+Space");
        const names = page.locator("#suggestions button");
        await names.first().waitFor();
        assert.deepEqual(await names.allTextContents(),["caption"]);
        await source.press("Tab");
        assert.equal(await source.inputValue(),start+"caption;続き");
    }
    const broken = 'say "和🦋"; ]\nmy ok = 3\nmy open = (1';
    await source.fill(broken);
    const inspect = page.locator("#inspection.problem");
    await inspect.filter({hasText:"1/2"}).waitFor();
    assert.equal(await editor.textContent(),broken);
    assert.deepEqual(await editor.locator(".issue").allTextContents(),["]"]);
    assert.equal(await editor.locator(".missing").count(),1);
    for (const i of [1,2,1]) {
        await inspect.click();
        const at = i === 1 ? broken.indexOf("]") : broken.length;
        assert.deepEqual(await source.evaluate(e=>[e.selectionStart,e.selectionEnd]),
            [at, i === 1 ? at+1 : at]);
        assert.ok((await inspect.textContent()).startsWith(i+"/2"));
    }
    await source.fill("my bad: int = true");
    await page.locator("#inspection.problem").filter({hasText:"expected int"}).waitFor();
    await page.locator("#inspection").click();
    assert.ok(await source.evaluate(e=>e.selectionStart<e.selectionEnd));
    await source.fill("my bad: int = 1");
    await editor.waitFor();
    assert.equal(await editor.locator(".issue").count(),0);
    assert.equal(await page.locator("#inspection.problem").count(),0);
    assert.doesNotMatch(await result.textContent(), /42|3$/);
    // The REPL test switches to the first example to reset the session.
    await page.locator("#example-search").fill("");
    await checkRepl(page, ready);
    // If even the initial download fails, keep the command available for
    // resubmission, and let the next worker request a fresh module.
    await page.route("**/*.wasm", route => route.fulfill({status: 503}));
    await page.reload();
    await ready();
    await page.locator("#repl-tab").click();
    const command = page.locator("#repl-input");
    await command.fill("1");
    await command.press("Enter");
    await page.locator("#repl-log .repl-error").filter({hasText: "503"}).waitFor();
    assert.equal(await command.inputValue(), "1");
    await page.unroute("**/*.wasm");
    await command.press("Enter");
    await page.locator("#repl-log .repl-value").waitFor();
    assert.equal(await page.locator("#repl-log .repl-value").textContent(), "1");
    assert.deepEqual(errors, []);
    console.log(count, "examples, language, search, diagnostics, cancellation, rerun, semantic tokens, jump, completion and REPL passed");
} finally {
    await browser?.close();
    await server.close();
}
