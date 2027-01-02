import assert from "node:assert/strict";

export async function checkRepl(page, ready) {
    const source = page.locator("#source");
    const input = page.locator("#repl-input");
    const log = page.locator("#repl-log");
    const last = log.locator(".repl-entry").last();
    async function enter(code) {
        if (code !== undefined) await input.fill(code);
        await input.press("Enter");
        await page.locator('#repl-form[aria-busy="false"]').waitFor();
    }
    async function expectValue(code, value) {
        await enter(code);
        assert.equal(await last.locator(".repl-value").textContent(), value);
    }

    // Starting the editor and evaluating the command have separate outcomes.
    const editorError = page.locator("#repl-editor-error");
    await page.getByRole("button", {name: "型の不一致", exact: true}).click();
    await ready();
    const originalError = await page.locator("#result").textContent();
    assert.match(originalError, /InconsistentTypes/);
    await page.locator("#repl-tab").click();
    await input.fill("1");
    await page.locator("#repl-submit").click();
    await page.locator('#repl-form[aria-busy="false"]').waitFor();
    assert.deepEqual(await last.locator(".repl-value").allTextContents(), ["1"]);
    assert.ok(await editorError.isVisible());
    await editorError.locator("summary").click();
    assert.match(await editorError.locator("pre").innerText(), /InconsistentTypes/);
    await editorError.locator("summary").click();
    await enter("my y = 10");
    await expectValue("y + 1", "11");
    await enter("unknown_name");
    assert.match(await last.locator(".repl-error").textContent(), /unknown_name/);
    await expectValue("y", "10");
    await page.locator("#repl-reset").click();
    assert.ok(await editorError.isHidden());
    await expectValue("1", "1");
    assert.ok(await editorError.isVisible());
    assert.equal(await page.locator("#result").textContent(), originalError);
    await source.fill("my x = 41\nsay x\nour twice f x = f (f x)");
    assert.ok(await editorError.isHidden());
    assert.equal(await log.textContent(), "");
    await page.locator("#run-button").click();
    await ready();
    const result = await page.locator("#result").textContent();
    assert.match(result, /^41/);
    assert.ok(await input.isHidden());
    await page.locator("#types-tab").click();
    assert.ok(await page.locator("#types").isVisible());
    assert.match(await page.locator("#types").textContent(), /^twice:/);
    await page.locator("#types-tab").press("ArrowRight");
    assert.ok(await input.isVisible());
    await page.locator("#repl-tab").click();
    assert.equal(await input.getAttribute("aria-label"), "式や定義を入力");
    assert.ok(await input.evaluate(e => e === document.activeElement));
    await expectValue("x + 1", "42");
    await expectValue("twice (\\x -> x + 1) 40", "42");
    await expectValue("[1,2].map(\\.add(1))", "[2, 3]");
    assert.deepEqual(await last.locator(".tok-method").allTextContents(), ["map","add"]);
    await expectValue("{my $n = 1; &n = 2; $n}", "2");
    assert.deepEqual(await last.locator(".tok-sigil").allTextContents(), ["$", "&", "$"]);
    await enter("my y = 10");
    await page.locator("#result-tab").click();
    assert.equal(await page.locator("#result").textContent(), result);
    await page.locator("#repl-tab").click();
    await expectValue(":t y", "int");
    await enter("missing_name");
    assert.ok(await last.locator(".repl-error").isVisible());
    await expectValue("y", "10");
    await input.fill("draft");
    await input.press("ArrowUp");
    assert.equal(await input.inputValue(), "y");
    await input.press("ArrowDown");
    assert.equal(await input.inputValue(), "draft");

    await enter("{");
    assert.equal(await input.inputValue(), "{\n");
    await page.keyboard.insertText("    my z = 32");
    await enter();
    await page.keyboard.insertText("    y + z\n}");
    await expectValue(undefined, "42");
    await enter("{");
    await input.press("Escape");
    assert.equal(await input.inputValue(), "");
    await input.fill("my add n =");
    await input.press("Shift+Enter");
    await page.keyboard.insertText("    n + y");
    await enter();
    assert.equal(await input.inputValue(), "my add n =\n    n + y\n");
    await enter();
    await expectValue("add 32", "42");
    await page.locator("#repl-reset").click();
    assert.equal(await log.textContent(), "");
    await enter("y");
    assert.ok(await last.locator(".repl-error").isVisible());
    await expectValue("x", "41");

    // Stop a long run without changing the result of the editor script.
    await input.fill("for i in 1..1000000000:\n    i + 1\n");
    await input.press("Enter");
    await page.locator("#repl-submit").click();
    assert.match(await last.textContent(), /停止/);
    assert.equal(await page.locator("#result").textContent(), result);
    await expectValue("x", "41");
    await source.fill("use std::stats::numeric::square as sq");
    assert.equal(await log.textContent(), "");
    await expectValue("sq 3.0", "9.0");
    await page.locator('[data-language-choice="en"]').click();
    await page.setViewportSize({width: 390, height: 844});
    await page.locator("#repl-help").click();
    assert.match(await last.textContent(), /:type expr/);
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
    await input.fill(":quit");
    await page.locator("#repl-submit").click();
    assert.ok(await page.locator("#result").isVisible());
    await page.locator("#repl-tab").click();
    assert.equal(await log.textContent(), "");
    await input.fill("draft");
    await page.locator(".example-button").first().click();
    await ready();
    await page.locator("#repl-tab").click();
    assert.equal(await input.inputValue(), "");
}
