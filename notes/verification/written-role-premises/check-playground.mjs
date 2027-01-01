import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { pathToFileURL } from 'node:url';

assert.ok(process.argv[2], 'usage: node check-playground.mjs <checkout>');
const root = resolve(process.argv[2]);
const wasm = resolve(root, 'web/playground/src/wasm');
const api = await import(pathToFileURL(wasm + '/yu_playground.js'));
api.initSync({module: readFileSync(wasm + '/yu_playground_bg.wasm')});
const src = readFileSync(resolve(root, 'crates/yu-core/tests/fixtures/role-premise-child.yu'), 'utf8');
const at = src.indexOf('secret', src.indexOf('where'));
const pg = new api.Playground();
try {
  const initial = JSON.parse(pg.run(src));
  assert.equal(initial.error, null, JSON.stringify(initial));
  assert.equal(initial.stdout, '7\n');
  const bad = JSON.parse(pg.run_edit(at, at + 6, 'absent'));
  assert.equal(bad.error?.message, 'Unknown("absent")', JSON.stringify(bad));
  assert.equal(bad.stdout, '');
  assert.equal(bad.error.start, at - 1);
  assert.equal(bad.error.end, at + 6);
  // Failed edits retain the last successful source. Check the qualified
  // call again after editing the declaration rather than the requirement.
  const changed = JSON.parse(pg.run_edit(0, 3, 'pub'));
  assert.equal(changed.error, null, JSON.stringify(changed));
  assert.equal(changed.stdout, initial.stdout);
  const restored = JSON.parse(pg.run_edit(0, 3, 'our'));
  for (const key of ['error','stdout','types','roots']) assert.deepEqual(restored[key], initial[key]);
  console.log('Written role premises: same-band edit, rejection, and restoration passed.');
} finally { pg.free(); }
