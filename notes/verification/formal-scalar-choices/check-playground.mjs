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
const negatives = fixture('formal-scalar-choices');
const controls = fixture('formal-scalar-choice-controls');
const fresh = source => {
  const p = new api.Playground();
  try { return JSON.parse(p.run(source)); } finally { p.free(); }
};
const prefix = '// 型 🦋\n';
for (const [text, choice, message] of negatives) {
  const source = prefix + text;
  const result = fresh(source);
  assert.equal(result.error?.message, message, source);
  assert.ok(Buffer.from(source).subarray(result.error.start, result.error.end)
    .toString('utf8').includes(choice), JSON.stringify(result.error));
  assert.equal(result.stdout, '', source);
  assert.deepEqual(result.roots, [], source);
}
for (const source of controls) {
  const result = fresh(prefix + source);
  assert.equal(result.error, null, source);
  assert.equal(result.stdout, '3\n', source);
}
const source = prefix + 'pub f((..0 | 1..):int)=7\nsay 3';
const at = Buffer.byteLength(source.slice(0, source.indexOf('1..')));
const p = new api.Playground();
try {
  const initial = JSON.parse(p.run(source));
  assert.equal(initial.error, null);
  assert.equal(initial.stdout, '3\n');
  const invalid = JSON.parse(p.run_edit(at, at + 1, '2'));
  assert.equal(invalid.error?.message, 'RefutableParameter');
  assert.deepEqual(invalid.error, fresh(source.replace('1..', '2..')).error);
  assert.equal(invalid.stdout, '');
  // A failed edit leaves the previously accepted source in place.
  const next = JSON.parse(p.run_edit(at, at + 1, '0'));
  assert.equal(next.error, null);
  assert.equal(next.stdout, '3\n');
  const restored = JSON.parse(p.run_edit(at, at + 1, '1'));
  for (const field of ['error', 'stdout', 'roots', 'types']) {
    assert.deepEqual(restored[field], initial[field], field);
  }
} finally {
  p.free();
}
console.log(`PASS ${negatives.length} negative and ${controls.length} control Playground cases, plus edit/restore`);
