// Exercise the original sources separately from the examples ported to the UI.
// Requires the yulang2-oracle tag, compiled Wasm builds and the native CLI.
import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { resolve } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import ts from "typescript";
import { initSync, Playground } from "../src/wasm/yu_playground.js";

const [, , legacyPath, cli] = process.argv;
if (!legacyPath || !cli) throw new Error("Expected the old wasm-bindgen directory and yulang binary");
const root = fileURLToPath(new URL("../../../", import.meta.url));
const tag = "yulang2-oracle";
const git = (...args) => execFileSync("git", args, { cwd: root, encoding: "utf8" });
const original = file => git("show", tag + ":" + file);

// Read cooked strings (including the callback lambda and escaped backticks)
// without executing historical JavaScript or requiring a browser.
function playgroundSources() {
    const source = original("web/playground/src/main.ts");
    const file = ts.createSourceFile("main.ts", source, ts.ScriptTarget.Latest);
    const field = (obj, key) => obj.properties.find(p => p.name.getText(file) === key).initializer;
    const result = new Map();
    for (const item of file.statements.filter(ts.isVariableStatement)) {
        for (const decl of item.declarationList.declarations) {
            if (decl.name.getText(file) !== "examples") continue;
            for (const example of decl.initializer.elements) {
                const name = field(field(example, "label"), "en").text;
                const text = field(example, "source");
                assert.ok(ts.isNoSubstitutionTemplateLiteral(text), name);
                result.set(name, text.text);
            }
        }
    }
    assert.equal(result.size, 19);
    return result;
}

const old = await import(pathToFileURL(resolve(legacyPath, "wasm.js")));
old.initSync({ module: readFileSync(resolve(legacyPath, "wasm_bg.wasm")) });
initSync({ module: readFileSync(new URL("../src/wasm/yu_playground_bg.wasm", import.meta.url)) });
const playground = new Playground();
const invalid = new Map([
    ["Type Mismatch", "InconsistentTypes"],
    ["Parameter Provenance", "InconsistentTypes"],
    ["Tuple Arity", "Arity"],
]);
const pending = new Set(["Config", "String Match"]);
let matched = 0;
let displayed = 0;
let rejected = 0;
for (const [name, source] of playgroundSources()) {
    if (name === "Tour") {
        assert.equal(source, readFileSync(resolve(root, "examples/showcase.yu"), "utf8"));
    }
    const out = JSON.parse(playground.run(source));
    if (invalid.has(name)) {
        // The compact legacy profile cannot generate full diagnostics.
        assert.equal(out.error?.message, invalid.get(name), name);
        assert.ok(out.error.start < out.error.end, name);
        assert.equal(out.stdout, "", name);
        rejected++;
    } else if (pending.has(name)) {
        console.log("Pending playground:", name, out.error?.message ?? "ran, output unverified");
    } else if (name === "Nondet Once") {
        // The compact profile has the search but lacks the display instance.
        // Compare the actual UI output to the old value before .say.
        assert.equal(source, readFileSync(resolve(root, "examples/playground/nondet-queue.yu"), "utf8"));
        assert.equal(out.error, null, name);
        const value = source.replace(/\.once\.say\s*$/, ".once\n");
        assert.notEqual(value, source);
        const baseline = old.run(value, "en");
        assert.equal(baseline.ok, true, name);
        assert.deepEqual(baseline.results.map(r => r.value), ["just (3, 4, 5)"], name);
        assert.equal(out.stdout, baseline.results[0].value + "\n", name);
        displayed++;
    } else {
        assert.equal(out.error, null, name);
        const baseline = old.run(source, "en");
        assert.equal(baseline.ok, true, name);
        assert.ok(out.stdout, name);
        let line = 0;
        const numbered = out.stdout.replace(/^.+/gm, text => "Out " + (++line) + ": " + text);
        assert.equal(numbered, baseline.stdout, name);
        matched++;
    }
}
playground.free();
assert.equal(rejected, invalid.size);
assert.equal(displayed, 1);
assert.equal(matched + displayed + rejected + pending.size, 19);
console.log("Playground:", matched, "matching stdout,", displayed, "displayed value,", rejected, "expected diagnostics");

// These standalone scripts need no file imports. Require a checked
// outcome for every original, including the open-ended search.
const roots = new Map([
    ["01", "25"], ["02", "(11, 21)"], ["03", "5"], ["04", "5"],
    ["05", "[5, 6, 7, 6, 7, 8, 7, 8, 9]"],
    ["06", "opt::just (3, 4, 5)"],
    ["07", "1"], ["08", "42"], ["09", "6, 2, 12, 12"],
    ["10", '(9, "3\\n6\\n")'],
    ["11", "(10, false)"], ["12", ""], ["13", "(), ()"],
]);
const scripts = git("ls-tree", "--name-only", tag + ":examples").split("\n")
    .filter(name => /^\d\d_.*\.yu$/.test(name));
assert.equal(scripts.length, 13);
assert.deepEqual(scripts.map(name => name.slice(0, 2)), [...roots.keys()]);
for (const file of scripts) {
    const number = file.slice(0, 2);
    const source = original("examples/" + file);
    if (number === "06" || number === "10") {
        assert.equal(source, readFileSync(resolve(root, "examples", file), "utf8"));
        const baseline = old.run(source, "en");
        assert.equal(baseline.ok, true, file);
        assert.equal(baseline.stdout, "", file);
        const prefix = number === "06" ? "opt::" : "";
        assert.deepEqual(baseline.results.map(r => prefix + r.value), [roots.get(number)], file);
    }
    const result = spawnSync(cli, ["run", "--print-roots", "-"], {
        encoding: "utf8", input: source, timeout: 5000,
    });
    if (result.error) throw result.error;
    assert.equal(result.signal, null, file);
    assert.equal(result.status, 0, file + " " + result.stderr);
    const stdout = number === "13" ? "Hello, World\n3\n" : "";
    assert.equal(result.stdout, stdout + "run roots [" + roots.get(number) + "]\n", file);
}
console.log("CLI: checked outputs of all", scripts.length, "numbered scripts");
