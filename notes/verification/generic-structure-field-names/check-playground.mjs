import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';

assert.ok(process.argv[2], 'usage: node check-playground.mjs <checkout>');
const root = resolve(process.argv[2]);
const wasm = resolve(root, 'web/playground/src/wasm');
const {initSync, Playground} = await import(pathToFileURL(wasm + '/yu_playground.js'));
initSync({module: readFileSync(wasm + '/yu_playground_bg.wasm')});
const cases = JSON.parse(readFileSync(resolve(root, 'crates/yu-core/tests/fixtures/generic-structure-field-names.json'), 'utf8'));
const prefix = '// 型 🦋\n';

function reject(r, source, name) {
    const start = Buffer.byteLength(source.slice(0, source.lastIndexOf('missing')));
    assert.equal(r.error?.message, 'Unknown("missing")', name);
    assert.equal(r.error.start, start, name);
    assert.equal(r.error.end, start + Buffer.byteLength('missing'), name);
    assert.equal(r.stdout, '', name);
    assert.deepEqual(r.roots, [], name);
}

for (const {name, source, error, stdout, types} of cases) {
    const p = new Playground();
    try {
        const input = prefix + source;
        const r = JSON.parse(p.run(input));
        if (error) {
            reject(r, input, name);
        } else {
            assert.equal(r.error, null, name + ': ' + JSON.stringify(r.error));
            assert.equal(r.stdout, stdout, name);
            assert.deepEqual(r.types, types, name);
        }
    } finally {
        p.free();
    }
}

// Failed edits to a field declaration must not execute any following
// statements. A restored declaration resolves with its original formals.
const source = prefix + cases.find(c => c.name === 'standard constructors').source;
const offset = source.indexOf("'a", source.indexOf('opt'));
const at = Buffer.byteLength(source.slice(0, offset));
const p = new Playground();
try {
    const before = JSON.parse(p.run(source));
    assert.equal(before.error, null);
    const invalid = source.slice(0, offset) + 'missing' + source.slice(offset + 2);
    reject(JSON.parse(p.run_edit(at, at + 2, 'missing')), invalid, 'edited generic field');
    const restored = JSON.parse(p.run_edit(at, at + 2, "'a"));
    for (const key of ['error', 'stdout', 'types', 'roots']) {
        assert.deepEqual(restored[key], before[key], key);
    }
} finally {
    p.free();
}
console.log(`PASS ${cases.length} generic field declarations and edit/restore`);
