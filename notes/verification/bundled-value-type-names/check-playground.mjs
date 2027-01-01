import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';

const wasm = resolve(process.argv[2], 'web/playground/src/wasm');
const {initSync, Playground} = await import(pathToFileURL(wasm + '/yu_playground.js'));
initSync({module: readFileSync(wasm + '/yu_playground_bg.wasm')});
const cases = JSON.parse(readFileSync(new URL('./cases.json', import.meta.url)));
const prefix = '// 型 🦋\n';
for (const {source, bad, out} of cases) {
    const p = new Playground();
    try {
        const input = prefix + source;
        const main = JSON.parse(p.analyze(input)).files.find(f => f.path === 'main.yu');
        const result = JSON.parse(p.run(input));
        if (bad) {
            const start = Buffer.from(input).indexOf('::'+bad);
            const end = start + Buffer.byteLength('::'+bad);
            const message = 'Unknown("'+bad+'")';
            assert.ok(main.problems.some(x => x.message === message &&
                x.range.start === start && x.range.end === end), source);
            assert.equal(result.error?.message, message, source);
            assert.equal(result.error.start, start);
            assert.equal(result.error.end, end);
            assert.equal(result.stdout, '');
            assert.deepEqual(result.roots, []);
        } else {
            assert.deepEqual(main.problems, [], source);
            assert.equal(result.error, null, source);
            assert.equal(result.stdout, out, source);
        }
    } finally { p.free(); }
}

// Warm the accepted revision, replace a declared type with a function of
// the same bundled module, then restore the last successful source.
const src = prefix + 'our f(x:std::data::result::result int str)=7\nsay 3';
const start = Buffer.from(src).indexOf('::result int str') + 2;
const p = new Playground();
try {
    const before = JSON.parse(p.run(src));
    assert.equal(before.error, null);
    const issue = JSON.parse(p.run_edit(start, start + 14, 'map'));
    assert.equal(issue.error?.message, 'Unknown("map")');
    assert.equal(issue.stdout, '');
    const restored = JSON.parse(p.run_edit(start, start + 14, 'result int str'));
    assert.equal(restored.error, null);
    for (const key of ['types', 'stdout', 'roots']) assert.deepEqual(restored[key], before[key]);
} finally { p.free(); }
console.log(cases.length + ' Playground cases and edit/restore passed');
