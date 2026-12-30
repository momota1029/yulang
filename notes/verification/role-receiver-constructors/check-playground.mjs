import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';

assert.ok(process.argv[2], 'usage: node check-playground.mjs <checkout>');
const root = resolve(process.argv[2]);
const wasm = resolve(root, 'web/playground/src/wasm');
const {initSync, Playground} = await import(pathToFileURL(wasm + '/yu_playground.js'));
initSync({module: readFileSync(wasm + '/yu_playground_bg.wasm')});
const cases = JSON.parse(readFileSync(resolve(root, 'crates/yu-core/tests/fixtures/role-receiver-constructors.json'), 'utf8'));
const prefix = '// 型 🦋\n';

function reject(result, source, error, receiver, name) {
    const start = Buffer.byteLength(source.slice(0, source.indexOf(`our ${receiver}.peek`) + 4));
    assert.equal(result.error?.message, error, name);
    assert.equal(result.error.start, start, name);
    assert.equal(result.error.end, start + Buffer.byteLength(receiver), name);
    assert.equal(result.stdout, '', name);
    assert.deepEqual(result.roots, [], name);
}
for (const {name, source, error, receiver, stdout, types} of cases) {
    const p = new Playground();
    try {
        const input = prefix + source;
        const result = JSON.parse(p.run(input));
        if (error) {
            reject(result, input, error, receiver, name);
        } else {
            assert.equal(result.error, null, name + ': ' + JSON.stringify(result.error));
            assert.equal(result.stdout, stdout, name);
            assert.deepEqual(result.types, types, name);
        }
    } finally {
        p.free();
    }
}

// Change an otherwise unused receiver name to the prelude variant.
// A failed edit must neither execute the method nor leave a stale result.
const source = prefix + cases.find(c => c.name === 'ordinary lexical binding').source;
const offset = source.lastIndexOf('our r.peek') + 4;
const at = Buffer.byteLength(source.slice(0, offset));
const p = new Playground();
try {
    const before = JSON.parse(p.run(source));
    assert.equal(before.error, null);
    const invalid = source.slice(0, offset) + 'nil' + source.slice(offset + 1);
    reject(JSON.parse(p.run_edit(at, at + 1, 'nil')), invalid,
        'Unsupported(IdentifierPattern)', 'nil', 'edited receiver');
    const restored = JSON.parse(p.run_edit(at, at + 1, 'r'));
    for (const key of ['error', 'stdout', 'types', 'roots']) {
        assert.deepEqual(restored[key], before[key], key);
    }
} finally {
    p.free();
}
console.log(`PASS ${cases.length} lexical role receiver cases and edit/restore`);
