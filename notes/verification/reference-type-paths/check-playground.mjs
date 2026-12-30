import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';

assert.ok(process.argv[2], 'usage: node check-playground.mjs <checkout>');
const root = resolve(process.argv[2]);
const dir = resolve(root, 'web/playground/src/wasm');
const {initSync, Playground} = await import(pathToFileURL(dir + '/yu_playground.js'));
initSync({module: readFileSync(dir + '/yu_playground_bg.wasm')});
const cases = JSON.parse(readFileSync(resolve(root, 'crates/yu-core/tests/fixtures/reference-type-paths.json'), 'utf8'));
const prefix = '// 名前 🦋\n';
for (const {name, source, error, span, types, stdout} of cases) {
    const p = new Playground();
    const input = prefix + source;
    try {
        const r = JSON.parse(p.run(input));
        if (error) {
            const start = Buffer.byteLength(input.slice(0, input.lastIndexOf(span)));
            assert.equal(r.error?.message, error, name);
            assert.equal(r.error.start, start, name);
            assert.equal(r.error.end, start + Buffer.byteLength(span), name);
            assert.equal(r.stdout, '', name);
            assert.deepEqual(r.roots, [], name);
        } else {
            assert.equal(r.error, null, name);
            assert.equal(r.stdout, stdout, name);
            assert.deepEqual(r.types, types, name);
        }
    } finally { p.free(); }
}
console.log(`PASS ${cases.length} reference type path programs`);
