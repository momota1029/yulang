import assert from "node:assert/strict";

// Shared by the site and the offline single-file build. Move a target in
// an unsaved chapter, complete its caller, and verify the exact selection.
export async function checkInspection(preview) {
    const input = preview.locator("#source");
    const tab = name => preview.locator('nav button[title="' + name + '.yu"]').click();
    const at = index => input.evaluate((e,i) => {e.focus(); e.setSelectionRange(i,i);}, index);
    await tab("experiment");
    const original = await input.inputValue();
    const shifted = "// 編集 🦋\n" + original;
    await input.fill(shifted);
    await tab("method");
    const source = await input.inputValue();
    const start = source.indexOf("experiment::results") + "experiment::".length;
    assert.equal(source.slice(start, start+7), "results");
    const partial = source.slice(0,start) + "res" + source.slice(start+7);
    await input.fill(partial);
    await at(start+3);
    await input.press("Control+Space");
    const list = preview.locator("#names");
    await list.waitFor();
    assert.deepEqual(await list.locator("button").allTextContents(), ["results"]);
    await input.press("Enter");
    assert.equal(await input.inputValue(),source);
    await at(start+2);
    await input.press("F12");
    await preview.locator('#filename').filter({hasText:"experiment.yu"}).waitFor();
    const expected = shifted.indexOf("pub results") + 4;
    assert.deepEqual(await input.evaluate(e=>[e.selectionStart,e.selectionEnd]), [expected,expected+7]);
    assert.equal(await input.inputValue(), shifted);
    await input.fill(original);
    await tab("main");
    await preview.locator("#pdf:enabled").waitFor();
}
