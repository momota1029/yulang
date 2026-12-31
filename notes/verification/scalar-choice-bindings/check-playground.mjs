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
const valid = fixture('scalar-choice-bindings');
const invalid = fixture('scalar-choice-binding-rejections');

const fresh = source => {
  const p = new api.Playground();
  try { return JSON.parse(p.run(source)); } finally { p.free(); }
};
const prefix = '// 型 🦋\n';
for (const {name, source, reference, stdout} of valid) {
  const result = fresh(prefix + source);
  const plain = fresh(prefix + reference);
  assert.equal(plain.error, null, name);
  assert.equal(result.error, null, name + ': ' + JSON.stringify(result.error));
  assert.equal(result.stdout, stdout, name);
  assert.equal(result.stdout, plain.stdout, name);
  assert.deepEqual(result.types, plain.types, name);
}
for (const {name, source, error} of invalid) {
  const result = fresh(prefix + source);
  assert.ok(result.error, name);
  if (error !== null) assert.equal(result.error.message, error, name);
  assert.equal(result.stdout, '', name);
  assert.deepEqual(result.roots, [], name);
}

// The name of a function is not a test, unlike the head of a value
// binding. An alias outside a value
// annotation retains the original nominal value, before conversion.
for (const [source, expected] of [
  ['my true x=42\nmy false x=3\nsay (true,false,if true: 1 else: 0)', '(true, false, 1)\n'],
  ['struct user_id { value: int }\ncast (x: user_id): int = x.value\nmy ((x:int) as y)=user_id {value:3}\nsay (x,y.value)', '(3, 3)\n'],
  ['struct user_id { value: int }\ncast (x: user_id): int = x.value\npub f(((x:int) as y))=(x,y)\nsay f(user_id {value:3})', '(3, 3)\n'],
  ['struct user_id { value: int }\ncast (x: user_id): int = x.value\npub f((((..0 | 1..) as x):int) as y)=(x,y)\nsay f(user_id {value:3})', '(3, 3)\n'],
]) {
  const control = fresh(source);
  assert.equal(control.error, null, source);
  assert.equal(control.stdout, expected, source);
}

// A newly uncovered integer invalidates the same exact source pattern.
// Neither the cached type nor the old execution can authorize it.
const source = prefix + 'pub f((..0 | 1.. as x):int)=x\nsay f(3)';
const at = Buffer.byteLength(source.slice(0, source.indexOf('1..')));
const p = new api.Playground();
try {
  const initial = JSON.parse(p.run(source));
  assert.equal(initial.error, null);
  assert.equal(initial.stdout, '3\n');
  const analysis = JSON.parse(p.analyze(source));
  assert.ok(analysis.files.some(f => f.path === 'main.yu'));
  assert.ok(analysis.files.filter(f => f.path === 'main.yu').every(f => f.problems.length === 0));

  const rejected = JSON.parse(p.run_edit(at, at + 1, '2'));
  assert.equal(rejected.error?.message, 'RefutableParameter');
  assert.deepEqual(rejected.error, fresh(source.replace('1..', '2..')).error);
  assert.equal(rejected.stdout, '');
  // Failed compilation retains the accepted source. Broaden the overlap,
  // then restore the original boundary and check the public type again.
  const changed = JSON.parse(p.run_edit(at, at + 1, '0'));
  assert.equal(changed.error, null);
  assert.equal(changed.stdout, '3\n');
  const restored = JSON.parse(p.run_edit(at, at + 1, '1'));
  for (const key of ['error', 'stdout', 'roots', 'types']) {
    assert.deepEqual(restored[key], initial[key], key);
  }
} finally { p.free(); }
console.log(`PASS ${valid.length} total scalar choices, ${invalid.length} rejections, analysis and edit/restore`);
