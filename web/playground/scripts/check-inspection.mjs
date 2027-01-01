import assert from "node:assert/strict";

// Shared by the site and the offline single-file build. Move a target in
// an unsaved chapter, complete its caller, and verify the exact selection.
export async function checkInspection(preview) {
    const input = preview.locator("#source");
    const tab = name => preview.locator('nav button[title="' + name + '.yu"]').click();
    const at = index => input.evaluate((e,i) => {e.focus(); e.setSelectionRange(i,i);}, index);
    const list = preview.locator("#names");
    const command = async (document, complete, partial, name, ...others) => {
        const pos = document.indexOf(complete);
        assert.ok(pos >= 0);
        const edited = document.replace(complete,partial);
        await input.fill(edited);
        await at(pos + partial.indexOf("("));
        await input.press("Control+Space");
        await list.waitFor();
        assert.deepEqual(await list.locator("button").allTextContents(), [name, ...others]);
        await input.press("Enter");
        assert.equal(await input.inputValue(), edited.replace(partial, "\\" + name + "("));
    };
    const diagnostic = async (file, other, document) => {
        const text = document + "\n\n\\proof{和文🦋\\unknown()}";
        await input.fill(text);
        const jump = preview.locator("#error button");
        await jump.waitFor();
        assert.equal(await jump.textContent(), file + ".yu の " + text.split("\n").length + " 行目へ");
        assert.match(await preview.locator("#error").textContent(), /「unknown」という名前が見つかりません/);
        assert.ok(await preview.locator("#pdf").isDisabled());
        await tab(other);
        await jump.click();
        assert.equal(await input.inputValue(), text);
        const start = text.lastIndexOf("unknown");
        assert.deepEqual(await input.evaluate(e=>[e.selectionStart,e.selectionEnd]), [start,start+7]);
        assert.ok(await input.evaluate(e=>e === document.activeElement));
        await input.fill(document);
        await preview.locator("#pdf:enabled").waitFor();
        assert.ok(await jump.isHidden());
    };
    // The scratch parse can complete an open call. It must never insert
    // its temporary closer or re-enable PDF export for this revision.
    const main = await input.inputValue();
    await command(main, "\\contents()", "\\conte(", "contents");
    await preview.locator("#error").waitFor();
    assert.ok(await preview.locator("#pdf").isDisabled());
    await input.fill(main);
    await preview.locator("#pdf:enabled").waitFor();
    await checkCommandFix(preview);
    await diagnostic("main", "method", main);
    await tab("experiment");
    const original = await input.inputValue();
    const shifted = "// 編集 🦋\n" + original;
    await input.fill(shifted);
    await tab("method");
    const source = await input.inputValue();
    await diagnostic("method", "main", source);
    // This bibliography is emitted by a command in the last chapter.
    // A missing key must still offer works, including the now uncited one.
    const short = "\\bib:check;";
    assert.ok(source.includes(short));
    const quoted = '\\bib("check")';
    const selection = () => input.evaluate(e => e.value.slice(e.selectionStart, e.selectionEnd));
    for (const [call, typo] of [[quoted, "ch-📚"], [short, "ch誤"]]) {
        const original = source.replace(short, call);
        const bad = source.replace(short, call.replace("check", typo));
        await input.fill(bad);
        const jump = preview.locator("#error button");
        await jump.waitFor();
        assert.ok((await preview.locator("#error").textContent()).includes("参考文献に「" + typo + "」"));
        await tab("main");
        await jump.click();
        assert.equal(await input.inputValue(), bad);
        const startKey = bad.indexOf(typo);
        assert.equal(await selection(), typo);
        await input.press("Control+Space");
        await list.waitFor();
        const rows = list.locator(".citation");
        assert.deepEqual(await rows.evaluateAll(items => items.map(i => i.value)), ["check","rules"]);
        assert.match(await rows.first().locator("small").textContent(), /固定行の改ページと最適性/);
        assert.ok(await preview.locator("#pdf").isDisabled());
        await input.press("Escape");
        await at(startKey+2);
        await input.press("Control+Space");
        await list.waitFor();
        assert.equal(await rows.count(), 1);
        await input.press("Enter");
        assert.equal(await input.inputValue(), original);
        await preview.locator("#pdf:enabled").waitFor();
    }
    await at(source.indexOf(short) + "\\bib:c".length);
    await input.press("Shift+F12");
    await list.waitFor();
    assert.match(await list.textContent(), /添付資料に同名の文献キーがありません/);
    assert.equal(await list.locator("button").count(), 0);
    await input.press("Enter");
    assert.equal(await input.inputValue(), source);
    assert.ok(await list.isHidden());
    await input.press("F12");
    await preview.locator("#filename").filter({hasText:"conclusion.yu"}).waitFor();
    assert.equal(await selection(), "\\books()");
    await tab("method");
    // The parent's two globs import proof and proof_heading from
    // mark::ams::theorem and proof_period from mark::typeset (§2.4).
    // The shortest name stays selected when all three match the prefix.
    await command(source, "\\proof(", "\\proo(", "proof", "proof_heading", "proof_period");
    assert.equal(await input.inputValue(), source);
    const start = source.indexOf("experiment::results") + "experiment::".length;
    assert.equal(source.slice(start, start+7), "results");
    const partial = source.slice(0,start) + "res" + source.slice(start+7);
    await input.fill(partial);
    await at(start+3);
    await input.press("Control+Space");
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

// Follow a diagnostic and complete the selection without touching the
// surrounding parentheses. On a short screen the list has to open above.
export async function checkCommandFix(preview, nearBottom = false) {
    const input = preview.locator("#source");
    const original = await input.inputValue();
    await input.fill(original.replace("\\contents()", "\\conte()"));
    await preview.locator("#error button").click();
    assert.equal(await input.evaluate(e=>e.value.slice(e.selectionStart,e.selectionEnd)), "conte");
    await input.press("ArrowRight");
    const name = preview.locator("#mirror .function").filter({hasText:/^conte$/});
    await name.waitFor();
    if (nearBottom) {
        await name.evaluate(node => {
            const editor = document.getElementById("source");
            editor.scrollTop += node.getBoundingClientRect().bottom - editor.getBoundingClientRect().bottom + 10;
        });
    }
    await input.press("Control+Space");
    const list = preview.locator("#names");
    await list.waitFor();
    const word = await name.boundingBox(), menu = await list.boundingBox(), box = await input.boundingBox();
    const gap = nearBottom ? word.y - (menu.y + menu.height) : menu.y - (word.y + word.height);
    assert.ok(gap >= 0 && gap <= 12, JSON.stringify({gap, word, menu, box}));
    assert.ok(menu.x >= box.x && menu.x + menu.width <= box.x + box.width);
    assert.ok(menu.y >= box.y && menu.y + menu.height <= box.y + box.height);
    await input.press("Enter");
    assert.equal(await input.inputValue(), original);
    await preview.locator("#pdf:enabled").waitFor();
}
