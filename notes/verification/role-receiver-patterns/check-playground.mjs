import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { pathToFileURL } from 'node:url';

assert.ok(process.argv[2], 'usage: node check-playground.mjs <checkout>');
const root = resolve(process.argv[2]);
const wasm = resolve(root, 'web/playground/src/wasm');
const { initSync, Playground } = await import(pathToFileURL(wasm + '/yu_playground.js'));
initSync({ module: readFileSync(wasm + '/yu_playground_bg.wasm') });
const cases = JSON.parse(readFileSync(new URL('./cases.json', import.meta.url), 'utf8'));
const prefix = '// 型 🦋\n';
function fresh(source) {
  const p = new Playground();
  try { return JSON.parse(p.run(source)); } finally { p.free(); }
}
function rejected(result, start, receiver, label) {
  assert.equal(result.error?.message, 'Unsupported(IdentifierPattern)', label);
  assert.equal(result.error.start, start, label);
  assert.equal(result.error.end, start + Buffer.byteLength(receiver), label);
  assert.equal(result.stdout, '', label);
  assert.deepEqual(result.roots, [], label);
}
for (const c of cases) {
  const source = prefix + c.source;
  const p = new Playground();
  try {
    const initial = JSON.parse(p.run(source));
    assert.equal(initial.error, null, c.name);
    assert.equal(initial.stdout, c.stdout, c.name);
    assert.deepEqual(initial.types, c.types, c.name);
    const pos = source.indexOf(c.binding);
    assert.ok(pos >= 0, c.name);
    const offset = Buffer.byteLength(source.slice(0, pos));
    const length = Buffer.byteLength(c.binding);
    const start = offset + Buffer.byteLength('our ');
    for (const receiver of ['true', 'false']) {
      const replacement = c.invalid.replaceAll('RECEIVER', receiver);
      const bad = source.replace(c.binding, replacement);
      const direct = fresh(bad);
      rejected(direct, start, receiver, c.name);
      const edit = JSON.parse(p.run_edit(offset, offset + length, replacement));
      rejected(edit, start, receiver, c.name);
      assert.deepEqual(edit.error, direct.error, c.name);
      const dormant = bad.slice(0, bad.indexOf(c.before_call)) + 'say 2';
      rejected(fresh(dormant), start, receiver, c.name);
      // Unsuccessful edits keep the last complete program.
      const restored = JSON.parse(p.run_edit(offset, offset + length, c.binding));
      for (const key of ['error', 'stdout', 'types', 'roots']) {
        assert.deepEqual(restored[key], initial[key], c.name);
      }
    }
  } finally { p.free(); }
}
console.log(`PASS ${cases.length} role receiver fixtures, Boolean rejection, and edit/restore`);
