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
for (const [text, literal] of fixture('written-product-formal-lexical')) {
  const source = prefix + text;
  const result = fresh(source);
  if (literal) {
    const start = Buffer.byteLength(source.slice(0, source.lastIndexOf('true')));
    assert.equal(result.error?.message, 'RefutableParameter', source);
    assert.equal(result.error.start, start, source);
    assert.equal(result.error.end, start + 4, source);
    assert.equal(result.stdout, '', source);
  } else {
    assert.equal(result.error, null, source);
    assert.equal(result.stdout, '2\n', source);
  }
}
// Check the ordinary Playground result independently of CPS limitations.
for (const [text, span, cause, output] of fixture('written-product-formal-deferred')) {
  const source = prefix + text;
  const result = fresh(source);
  if (output !== null) {
    assert.equal(result.error, null, source);
    assert.equal(result.stdout, output, source);
  } else {
    const start = Buffer.byteLength(source.slice(0, source.indexOf(span)));
    assert.equal(result.error?.message, cause, source);
    assert.equal(result.error.start, start, source);
    assert.equal(result.error.end, start + Buffer.byteLength(span), source);
    assert.equal(result.stdout, '', source);
  }
}
for (const [text, binder, invalidBinder] of [
  ['pub f((x,y):(int,int))=y\nsay 2', 'x,y', '0,y'],
  ['pub f((x,y):(int,list (list never)))=x\nsay 2', 'x,y', '0,y'],
  ['pub f ({a:x}: {a:int})=x\nsay 2', 'x}', '0}'],
]) {
  const source = prefix + text;
  const at = Buffer.byteLength(source.slice(0, source.indexOf(binder)));
  const p = new api.Playground();
  try {
    const initial = JSON.parse(p.run(source));
    assert.equal(initial.error, null);
    assert.equal(initial.stdout, '2\n');
    const invalid = JSON.parse(p.run_edit(at, at + 1, '0'));
    assert.equal(invalid.error?.message, 'RefutableParameter');
    assert.deepEqual(invalid.error, fresh(source.replace(binder, invalidBinder)).error);
    assert.equal(invalid.stdout, '');
    const restored = JSON.parse(p.run_edit(at, at + 1, 'x'));
    for (const field of ['error', 'stdout', 'roots', 'types']) {
      assert.deepEqual(restored[field], initial[field], field);
    }
  } finally {
    p.free();
  }
}
console.log(`PASS ${negatives.length} negative and ${controls.length} control Playground cases, plus lexical alias, existing subset limits, and edit/restore checks`);
