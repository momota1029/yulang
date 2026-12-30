import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { pathToFileURL } from 'node:url';

assert.ok(process.argv[2], 'usage: node check-playground.mjs <checkout>');
const root = resolve(process.argv[2]);
const wasm = resolve(root, 'web/playground/src/wasm');
const api = await import(pathToFileURL(wasm + '/yu_playground.js'));
api.initSync({ module: readFileSync(wasm + '/yu_playground_bg.wasm') });
const src = readFileSync(resolve(root, 'crates/yu-core/tests/fixtures/ordinary-unit-role-argument.yu'), 'utf8');
const stdout = '6\n5\n7\n8\n10\n10\n12\n11\n12\n';
const fresh = source => {
  const p = new api.Playground();
  try { return JSON.parse(p.run(source)); } finally { p.free(); }
};
const p = new api.Playground();
try {
  const initial = JSON.parse(p.run(src));
  assert.equal(initial.error, null, JSON.stringify(initial.error));
  assert.equal(initial.stdout, stdout);
  assert.deepEqual(initial.types, [['call', '() -> int']]);

  const part = 'our r.peek: () -> int';
  const at = src.indexOf(part);
  assert.ok(at >= 0);
  const offset = Buffer.byteLength(src.slice(0, at));
  const bad = part.replace('() -> int', 'int -> int');
  const failed = JSON.parse(p.run_edit(offset, offset + Buffer.byteLength(part), bad));
  assert.equal(failed.error?.message, 'Unsupported(Pattern)', JSON.stringify(failed));
  assert.equal(failed.stdout, '');
  assert.deepEqual(failed.error, fresh(src.replace(part, bad)).error);

  // Failed compilation retains the last successful source.
  const valid = part.replace('() -> int', 'unit -> int');
  const changed = JSON.parse(p.run_edit(offset, offset + Buffer.byteLength(part), valid));
  assert.equal(changed.error, null, JSON.stringify(changed.error));
  assert.equal(changed.stdout, stdout);
  assert.deepEqual(changed.types, initial.types);
  const restored = JSON.parse(p.run_edit(offset, offset + Buffer.byteLength(valid), part));
  for (const key of ['error', 'stdout', 'types', 'roots']) assert.deepEqual(restored[key], initial[key], key);

  const header = "role Read 'r:\n    our r.peek: () -> int\nimpl Read int:\n    our r.peek () = r";
  const cases = [
    ['non-unit argument', header + '\nsay: (7).peek 1', 'InconsistentTypes'],
    ['non-unit declaration', header.replace('() -> int', 'int -> int'), 'Unsupported(Pattern)'],
    ['function argument', header.replace('() -> int', '(() -> int) -> int'), 'Unsupported(Pattern)'],
    ['missing argument', header.replace('r.peek () =', 'r.peek ='), 'Arity'],
    ['extra argument', header.replace('r.peek () =', 'r.peek () _ ='), 'Arity'],
    ['one-tuple argument', header.replace('r.peek () =', 'r.peek ((),) ='), 'Unsupported(Pattern)'],
    ['alias pattern', header.replace('r.peek () =', 'r.peek (() as v) ='), 'Unsupported(Pattern)'],
    ['undeclared effect', header.replace('() = r', '() = {say r; r}'), 'UndeclaredEffect("out")'],
  ];
  for (const [name, source, cause] of cases) {
    const r = fresh(source);
    assert.equal(r.error?.message, cause, name + ': ' + JSON.stringify(r));
    assert.equal(r.stdout, '', name);
  }
  console.log('ordinary Unit role arguments: fixture, precise failures, and incremental edits passed');
} finally { p.free(); }
