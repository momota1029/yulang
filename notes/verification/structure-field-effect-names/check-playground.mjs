import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';

assert.ok(process.argv[2], 'usage: node check-playground.mjs <checkout>');
const root = resolve(process.argv[2]);
const wasm = resolve(root, 'web/playground/src/wasm');
const {initSync, Playground} = await import(pathToFileURL(wasm + '/yu_playground.js'));
initSync({module: readFileSync(wasm + '/yu_playground_bg.wasm')});
const cases = JSON.parse(readFileSync(resolve(root, 'crates/yu-core/tests/fixtures/structure-field-effect-names.json'), 'utf8'));
const prefix = '// 型 🦋\n';

function reject(r, source, name, span = 'missing', error = 'Unknown("missing")') {
    const start = Buffer.byteLength(source.slice(0, source.lastIndexOf(span)));
    assert.equal(r.error?.message, error, name);
    assert.equal(r.error.start, start, name);
    assert.equal(r.error.end, start + Buffer.byteLength(span), name);
    assert.equal(r.stdout, '', name);
    assert.deepEqual(r.roots, [], name);
}

for (const {name, source, error, stdout, types, span} of cases) {
    const p = new Playground();
    try {
        const input = prefix + source;
        const r = JSON.parse(p.run(input));
        if (error) {
            reject(r, input, name, span, error);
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
// statements. A restored declaration resolves with its original named family.
for (const [name, needle, from] of [
    ['monomorphic named family', 'ask', 'ask'],
    ['nested list type supplied to family', 'list int', 'int'],
]) {
    const source = prefix + cases.find(c => c.name === name).source;
    const offset = source.indexOf(needle, source.indexOf('struct')) + needle.lastIndexOf(from);
    const at = Buffer.byteLength(source.slice(0, offset));
    const p = new Playground();
    try {
        const before = JSON.parse(p.run(source));
        assert.equal(before.error, null);
        const invalid = source.slice(0, offset) + 'missing' + source.slice(offset + from.length);
        reject(JSON.parse(p.run_edit(at, at + from.length, 'missing')), invalid, name);
        // A rejected edit leaves the last successful source in place.
        const restored = JSON.parse(p.run_edit(at, at + from.length, from));
        for (const key of ['error', 'stdout', 'types', 'roots']) {
            assert.deepEqual(restored[key], before[key], key);
        }
    } finally {
        p.free();
    }
}
console.log(`PASS ${cases.length} callback effect declarations and two edit/restore checks`);
