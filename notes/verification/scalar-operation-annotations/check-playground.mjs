import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';

assert.ok(process.argv[2], 'usage: node check-playground.mjs <checkout>');
const root = resolve(process.argv[2]);
const wasm = resolve(root, 'web/playground/src/wasm');
const {initSync, Playground} = await import(pathToFileURL(wasm + '/yu_playground.js'));
initSync({module: readFileSync(wasm + '/yu_playground_bg.wasm')});
const fixture = name => JSON.parse(readFileSync(
    resolve(root, 'crates/yu-core/tests/fixtures', name + '.json'), 'utf8'));
const valid = fixture('scalar-operation-annotations');
const invalid = fixture('scalar-operation-annotation-rejections');
const prefix = '// 型 🦋\n';

function fresh(source) {
    const p = new Playground();
    try { return JSON.parse(p.run(source)); } finally { p.free(); }
}
function reject(result, source, at, name) {
    const start = Buffer.byteLength(source.slice(0, source.lastIndexOf(at)));
    assert.equal(result.error?.message, 'InconsistentTypes', name);
    assert.equal(result.error.start, start, name);
    assert.equal(result.error.end, start + Buffer.byteLength(at), name);
    assert.equal(result.stdout, '', name);
    assert.deepEqual(result.roots, [], name);
}
for (const {name, source, reference, stdout, types} of valid) {
    const result = fresh(prefix + source);
    const equivalent = fresh(prefix + reference);
    assert.equal(result.error, null, name + ': ' + JSON.stringify(result.error));
    assert.equal(equivalent.error, null, name);
    assert.equal(result.stdout, stdout, name);
    assert.deepEqual(result.types, types, name);
    for (const key of ['stdout', 'roots', 'types']) {
        assert.deepEqual(result[key], equivalent[key], name + ': ' + key);
    }
}
for (const row of invalid) {
    const source = prefix + row.source;
    reject(fresh(source), source, row.at, row.name);
}

// Changing a single annotation changes the arm's representation;
// an incompatible edit must not execute the handler or keep its result.
const source = prefix + valid[0].source;
const at = Buffer.byteLength(source.slice(0, source.indexOf('float')));
const p = new Playground();
try {
    const initial = JSON.parse(p.run(source));
    assert.equal(initial.error, null);
    assert.equal(initial.stdout, '41.0\n1\n');
    reject(JSON.parse(p.run_edit(at, at + 5, 'bool')),
        source.replace('float', 'bool'), 'bool', 'incompatible edit');

    const rational = JSON.parse(p.run_edit(at, at + 5, 'rat'));
    assert.equal(rational.error, null);
    assert.equal(rational.stdout, '41/1\n1\n');
    assert.deepEqual(rational.types, initial.types);
    const restored = JSON.parse(p.run_edit(at, at + 3, 'float'));
    for (const key of ['error', 'stdout', 'types', 'roots']) {
        assert.deepEqual(restored[key], initial[key]);
    }
} finally {
    p.free();
}
console.log(`PASS ${valid.length} scalar operation annotations and ${invalid.length} rejected annotations, with edit/restore`);
