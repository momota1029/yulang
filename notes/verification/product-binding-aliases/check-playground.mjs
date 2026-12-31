import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { pathToFileURL } from 'node:url';

assert.ok(process.argv[2], 'usage: node check-playground.mjs <checkout>');
const root = resolve(process.argv[2]);
const wasm = resolve(root, 'web/playground/src/wasm');
const api = await import(pathToFileURL(wasm + '/yu_playground.js'));
api.initSync({ module: readFileSync(wasm + '/yu_playground_bg.wasm') });
const fixture = name => JSON.parse(readFileSync(
  resolve(root, 'crates/yu-core/tests/fixtures', name + '.json'), 'utf8'));
const valid = fixture('product-binding-aliases');
const invalid = fixture('product-binding-alias-rejections');
const fresh = source => {
  const p = new api.Playground();
  try { return JSON.parse(p.run(source)); } finally { p.free(); }
};
const prefix = '// 型 🦋\n';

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
for (const {name, source, error} of invalid) {
  const result = fresh(prefix + source);
  assert.equal(result.error?.message, error, name);
  assert.equal(result.stdout, '', name);
  assert.deepEqual(result.roots, [], name);
}

// Changing an annotation on the whole pattern changes the alias and
// both projected values together; the initializer still runs once.
const source = prefix + 'pub (x,y) as pair:(float,int)={say 9; (1,2)}\nsay (x,y,pair)';
const at = Buffer.byteLength(source.slice(0, source.indexOf('float')));
const p = new api.Playground();
try {
  const initial = JSON.parse(p.run(source));
  assert.equal(initial.error, null);
  assert.equal(initial.stdout, '9\n(1.0, 2, (1.0, 2))\n');
  assert.deepEqual(initial.types, [['pair', '(float, int)'], ['x', 'float'], ['y', 'int']]);

  const invalidEdit = JSON.parse(p.run_edit(at, at + 5, 'bool'));
  assert.equal(invalidEdit.error?.message, 'InconsistentTypes');
  assert.deepEqual(invalidEdit.error, fresh(source.replace('float', 'bool')).error);
  assert.equal(invalidEdit.stdout, '');

  const rational = JSON.parse(p.run_edit(at, at + 5, 'rat'));
  assert.equal(rational.error, null);
  assert.equal(rational.stdout, '9\n(1/1, 2, (1/1, 2))\n');
  assert.deepEqual(rational.types, [['pair', '(rat, int)'], ['x', 'rat'], ['y', 'int']]);

  const restored = JSON.parse(p.run_edit(at, at + 3, 'float'));
  for (const field of ['error', 'stdout', 'roots', 'types']) {
    assert.deepEqual(restored[field], initial[field], field);
  }
} finally { p.free(); }
console.log(`PASS ${valid.length} positive and ${invalid.length} rejected product alias cases, with edit/restore`);
