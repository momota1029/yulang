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
const stdout = '6\n5\n7\n8\n10\n10\n12\n11\n12\n20\n21\n7\n10\n8\n12\n';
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
  const grouped = "role Read 'r:\n    our r.peek: int -> int\nimpl Read int:\n    our r.peek FORMAL = r + u\nsay: (7).peek(3)";
  for (const formal of ['u', '(u)', '((u))']) {
    const r = fresh(grouped.replace('FORMAL', formal));
    assert.equal(r.error, null, JSON.stringify(r));
    assert.equal(r.stdout, '10\n');
  }
  for (const formal of ['(u,)', '(u as v)', '(u: bool)', '(r)']) {
    const r = fresh(grouped.replace('FORMAL', formal).replace('r + u', 'r'));
    assert.equal(r.error?.message, 'Unsupported(Pattern)', formal + ': ' + JSON.stringify(r));
    assert.equal(r.stdout, '', formal);
  }
  for (const [domain, actual] of [['int', '3'], ['bool', 'false']]) {
    for (const formal of ['true', 'false', '(true)', '((false))']) {
      const source = grouped.replace('int -> int', domain + ' -> int')
        .replace('FORMAL', formal).replace('r + u', 'r').replace('peek(3)', 'peek(' + actual + ')');
      const r = fresh(source);
      assert.equal(r.error?.message, 'Unsupported(IdentifierPattern)', JSON.stringify(r));
      assert.equal(r.stdout, '');
    }
  }
  for (const formal of ['red', '(red)']) {
    const source = 'enum color=red|blue\nuse color::*\n' + grouped.replace('FORMAL', formal).replace('r + u', 'r');
    const r = fresh(source);
    assert.equal(r.error?.message, 'Unsupported(IdentifierPattern)', JSON.stringify(r));
    assert.equal(r.stdout, '');
  }
  for (const prefix of ['enum color=red|blue', 'enum color:\n    red int\n    blue\nuse color::*']) {
    const r = fresh(prefix + '\n' + grouped.replace('FORMAL', '(red)').replace('r + u', 'r + red'));
    assert.equal(r.error, null, JSON.stringify(r));
    assert.equal(r.stdout, '10\n');
  }
  const selfRole = readFileSync(resolve(root, 'crates/yu-core/tests/fixtures/self-role-argument.yu'), 'utf8');
  for (const formal of ['u', '(u)', '((u))']) {
    const r = fresh(selfRole.replace('((u))', formal));
    assert.equal(r.error, null, JSON.stringify(r));
    assert.equal(r.stdout, '10\n12\n');
  }
  for (const [prefix, formal] of [
    ['', 'true'], ['', '(false)'], ['', 'nil'], ['', '(nil)'],
    ['enum color=red|blue\nuse color::*\n', '(red)'],
  ]) {
    const r = fresh(prefix + selfRole.replace('((u))', formal).replace('x+u', '42'));
    assert.equal(r.error?.message, 'Unsupported(IdentifierPattern)', JSON.stringify(r));
    assert.equal(r.stdout, '');
  }
  // Editing a self-typed method must invalidate the prior success.
  const self = new api.Playground();
  try {
    const initial = JSON.parse(self.run(selfRole));
    assert.equal(initial.error, null, JSON.stringify(initial));
    const at = selfRole.indexOf('((u)) = x+u');
    assert.ok(at >= 0);
    const offset = Buffer.byteLength(selfRole.slice(0, at));
    const old = '((u)) = x+u', invalid = '(true) = 42', valid = 'u = x+u';
    const failed = JSON.parse(self.run_edit(offset, offset + Buffer.byteLength(old), invalid));
    assert.equal(failed.error?.message, 'Unsupported(IdentifierPattern)', JSON.stringify(failed));
    assert.deepEqual(failed.error, fresh(selfRole.replace(old, invalid)).error);
    assert.equal(failed.stdout, '');
    const changed = JSON.parse(self.run_edit(offset, offset + Buffer.byteLength(old), valid));
    assert.equal(changed.error, null, JSON.stringify(changed));
    assert.equal(changed.stdout, initial.stdout);
    const restored = JSON.parse(self.run_edit(offset, offset + Buffer.byteLength(valid), old));
    for (const key of ['error', 'stdout', 'types', 'roots']) assert.deepEqual(restored[key], initial[key], key);
  } finally { self.free(); }
  console.log('ordinary and self-typed role arguments: fixtures, precise failures, and incremental edits passed');
} finally { p.free(); }
