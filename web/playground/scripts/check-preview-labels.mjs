// Exercise chapter label lookup without running the timing harness.
import assert from "node:assert/strict";
import {pathToFileURL} from "node:url";
import {chromium} from "playwright-core";

const browser = await chromium.launch({executablePath:process.env.CHROMIUM});
try {
    const page = await browser.newPage({locale:"ja-JP"});
    page.setDefaultTimeout(15000);
    const errors = [];
    page.on("pageerror", e => errors.push(String(e)));
    await page.context().setOffline(true);
    await page.goto(pathToFileURL(process.argv[2]).href);
    const input = page.locator("#source");
    const select = index => input.evaluate((e,i) => {e.focus(); e.setSelectionRange(i,i);}, index);
    await page.locator("#pdf:enabled").waitFor();
    const original = await input.inputValue();
    const start = original.indexOf("walk;");
    assert.ok(start > 0);
    for (const fragment of ["w","walk"]) {
        await input.fill(original.replace("walk;", fragment+";"));
        await select(start+1);
        await input.press("Control+Space");
        const list = page.locator("#names");
        await list.waitFor();
        assert.deepEqual(await list.locator("button").allTextContents(), ["walk"]);
        await input.press("Tab");
        assert.equal((await input.inputValue()).slice(start, start+5),"walk;");
        assert.equal(await input.inputValue(),original);
        await page.locator("#pdf:enabled").waitFor();
    }
    await select(start+1);
    await input.press("F12");
    await page.locator("#filename").filter({hasText:"method.yu"}).waitFor();
    const child = await input.inputValue();
    const equation = child.indexOf("$$:walk") + 3;
    assert.deepEqual(await input.evaluate(e=>[e.selectionStart,e.selectionEnd]),[equation,equation+4]);
    assert.equal(await page.locator("#pdf").isEnabled(),true);
    assert.deepEqual(errors,[]);
    console.log("Offline equation completion and jump from parent to child OK");
} finally {
    await browser.close();
}
