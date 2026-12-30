import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';

const root = process.argv[2];
const wasm = root + '/web/playground/src/wasm/yu_playground';
const {initSync, Playground} = await import(pathToFileURL(wasm + '.js'));
initSync({module: readFileSync(wasm + '_bg.wasm')});

const source = 'struct p {a:list int}\nour f x=x.a[0]+1\nsay: f (p {a:[1]})';
const p = new Playground();
const before = JSON.parse(p.run(source));
assert.equal(before.error, null);
assert.equal(before.stdout, '2\n');
const field = source.indexOf('x.a') + 2;
const missing = JSON.parse(p.run_edit(field, field+1, 'b'));
assert.ok(missing.error);
const after = JSON.parse(p.run_edit(field, field+1, 'a'));
assert.equal(after.error, null);
assert.equal(after.stdout, before.stdout);
console.log('PASS nominal list field, missing field, and restored edit');
