import assert from "node:assert/strict";

export async function checkDrafts(page, ready) {
    const choices = page.locator(".example-button");
    const first = choices.first();
    const second = choices.nth(1);
    const source = page.locator("#source");
    const result = page.locator("#result");
    const restore = page.locator("#restore-example");
    const original = await source.inputValue();
    const output = await result.textContent();
    const changed = 'say "試作 🦋"';
    await source.fill(changed);
    const pending = await result.textContent();
    await first.click();
    assert.equal(await source.inputValue(), changed);
    assert.ok(await restore.isVisible());
    await second.click();
    await ready();
    assert.match(await first.getAttribute("aria-label"), /edited/);
    assert.ok(await restore.isHidden());
    const other = await source.inputValue();
    await source.fill("");
    const size = page.viewportSize();
    await page.setViewportSize({width: 320, height: 760});
    assert.ok(await page.locator("#run-button").evaluate(button =>
        button.getBoundingClientRect().right <= innerWidth));
    await page.setViewportSize(size);
    await first.click();
    assert.equal(await source.inputValue(), changed);
    assert.equal(await result.textContent(), pending);
    assert.equal(await page.locator("#types").textContent(), pending);
    await source.press("Control+Enter");
    await ready();
    assert.equal(await result.textContent(), "試作 🦋");
    await page.locator('[data-language-choice="ja"]').click();
    assert.equal(await restore.textContent(), "元の例に戻す");
    page.once("dialog", dialog => dialog.dismiss());
    await restore.click();
    assert.equal(await source.inputValue(), changed);
    page.once("dialog", dialog => dialog.accept());
    await restore.click();
    await ready();
    assert.ok(await restore.isHidden());
    assert.equal(await source.inputValue(), original);
    await second.click();
    assert.equal(await source.inputValue(), "");
    assert.ok(await restore.isVisible());
    // Typing the original code also makes this example clean.
    await source.fill(other);
    assert.ok(await restore.isHidden());
    await page.locator('[data-language-choice="en"]').click();
    await first.click();
    await ready();
    assert.equal(await result.textContent(), output);
}
