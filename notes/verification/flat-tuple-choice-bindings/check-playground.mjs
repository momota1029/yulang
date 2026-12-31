import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { pathToFileURL } from 'node:url';

assert.ok(process.argv[2], 'usage: node check-playground.mjs <checkout>');
const root = resolve(process.argv[2]);
const wasm = resolve(root, 'web/playground/src/wasm');
const api = await import(pathToFileURL(wasm + '/yu_playground.js'));
api.initSync({ module: readFileSync(wasm + '/yu_playground_bg.wasm') });
const fixture = readFileSync(resolve(root, 'crates/yu-core/tests/fixtures/tuple-choice-bindings.yu'), 'utf8');
const fresh = source => {
  const p = new api.Playground();
  try { return JSON.parse(p.run(source)); } finally { p.free(); }
};

const r = fresh(fixture);
assert.equal(r.error, null, JSON.stringify(r.error));
assert.equal(r.stdout, '90\n1\n2\n1\n3\n8\n9\n5\n7\n8\n9\n100\n6\n7\n4\n(11, (11, 12))\n(12, 12)\n');
for (const name of ['choose', 'first', 'choose_flag']) {
  assert.ok(r.types.some(([binding, scheme]) => binding === name && scheme.includes('->')), JSON.stringify(r.types));
}

const payloads = readFileSync(resolve(root, 'crates/yu-core/tests/fixtures/tuple-choice-payloads.yu'), 'utf8');
const pr = fresh(payloads);
assert.equal(pr.error, null, JSON.stringify(pr.error));
assert.equal(pr.stdout, '5\n4\n(1, 12, 12)\n1\n[3]\n9\n');

const negatives = [
  ['my ((x,_) | (_,y)) = (1,2)\n42', 'AlternativeBindings'],
  ['my ((x,_) | (x,x)) = (1,2)\n42', 'Duplicate("x")'],
  ['our f ((x,_) | (_,y)) = x\nsay 42', 'AlternativeBindings'],
  ['our f ((x,_) | (x,x)) = x\nsay 42', 'Duplicate("x")'],
  ['my f = \\((x,_) | (_,y)) -> x\nsay 42', 'AlternativeBindings'],
  ['my ((x,0) | (0,x)) = (0,2)\n42', 'RefutableParameter'],
  ['pub f ((x,0) | (0,x)) = x\nsay 3', 'RefutableParameter'],
  ['pub f ((x,_) | (_,x,_)) = x\nsay 3', 'Arity'],
  ['pub f ((x,_) | (_,y,_)) = x\nsay 3', 'Arity'],
  ['my ((x,_) | (x,0)) = (1,true)\n42', null],
  ['our f ((x,_) | (x,0)) = x + 0\nsay: f (1,true)', null],
  ['my ((x,_) | (_,x)) = (1,2,3)\n42', null],
  ['my ((x,_) | (_,x,_)) = (1,2)\n42', null],
];
for (const [text, message] of negatives) {
  const source = '// 型 🦋\n' + text;
  const result = fresh(source);
  assert.ok(result.error, source);
  if (message !== null) assert.equal(result.error.message, message, source);
  assert.equal(result.stdout, '', source);
  assert.deepEqual(result.roots, [], source);
}
const booleanNames = fresh('my true x=42\nmy false x=3\nsay (true,false,if true: 1 else: 0)');
assert.equal(booleanNames.error, null, JSON.stringify(booleanNames.error));
assert.equal(booleanNames.stdout, '(true, false, 1)\n');
const booleanValue = fresh('my true=42\nsay 3');
assert.equal(booleanValue.error?.message, 'RefutableParameter');
assert.equal(booleanValue.stdout, '');

const source = '// 型 🦋\nmy ((x,0) | (_,x)) = (1,2)\nsay x';
const p = new api.Playground();
try {
  const initial = JSON.parse(p.run(source));
  assert.equal(initial.error, null);
  assert.equal(initial.stdout, '2\n');
  // Changing a dormant alternative's name must still invalidate the
  // whole binding. A failed compilation retains the accepted source.
  const right = Buffer.byteLength(source.slice(0, source.indexOf('(_,x)') + 3));
  const invalid = JSON.parse(p.run_edit(right, right + 1, 'y'));
  assert.equal(invalid.error?.message, 'AlternativeBindings');
  assert.equal(invalid.stdout, '');
  assert.deepEqual(invalid.error, fresh(source.replace('(_,x)', '(_,y)')).error);
  // From the accepted source, make the first path match, then restore.
  const left = Buffer.byteLength(source.slice(0, source.indexOf('x,0') + 2));
  const other = JSON.parse(p.run_edit(left, left + 1, '2'));
  assert.equal(other.error, null);
  assert.equal(other.stdout, '1\n');
  const restored = JSON.parse(p.run_edit(left, left + 1, '0'));
  for (const key of ['error', 'stdout', 'types', 'roots']) assert.deepEqual(restored[key], initial[key], key);
} finally { p.free(); }
console.log('PASS total flat tuple choice bindings, ' + negatives.length + ' rejection controls, and edit/restore');
