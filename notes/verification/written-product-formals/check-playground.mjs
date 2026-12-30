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
const negatives = fixture('written-product-formals');
const controls = fixture('written-product-formal-controls');
const fresh = source => {
  const p = new api.Playground();
  try { return JSON.parse(p.run(source)); } finally { p.free(); }
};
const prefix = '// 型 🦋\n';
for (const [text, leaf] of negatives) {
  const source = prefix + text;
  const result = fresh(source);
  assert.equal(result.error?.message, 'RefutableParameter', source);
  assert.equal(Buffer.from(source).subarray(result.error.start, result.error.end)
    .toString('utf8'), leaf, JSON.stringify(result.error));
  assert.equal(result.stdout, '', source);
  assert.deepEqual(result.roots, [], source);
}
for (const [text, stdout] of controls) {
  const source = prefix + text;
  const result = fresh(source);
  assert.equal(result.error, null, source);
  assert.equal(result.stdout, stdout, source);
}
const source = prefix + 'pub f((x,y):(int,int))=y\nsay 2';
const at = Buffer.byteLength(source.slice(0, source.indexOf('x,y')));
const p = new api.Playground();
try {
  const initial = JSON.parse(p.run(source));
  assert.equal(initial.error, null);
  assert.equal(initial.stdout, '2\n');
  const invalid = JSON.parse(p.run_edit(at, at + 1, '0'));
  assert.equal(invalid.error?.message, 'RefutableParameter');
  assert.deepEqual(invalid.error, fresh(source.replace('x,y', '0,y')).error);
  assert.equal(invalid.stdout, '');
  const restored = JSON.parse(p.run_edit(at, at + 1, 'x'));
  for (const field of ['error', 'stdout', 'roots', 'types']) {
    assert.deepEqual(restored[field], initial[field], field);
  }
} finally {
  p.free();
}
console.log(`PASS ${negatives.length} negative and ${controls.length} control Playground cases, plus edit/restore`);
