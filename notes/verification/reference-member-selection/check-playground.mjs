import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';

assert.ok(process.argv[2], 'usage: node check-playground.mjs <checkout>');
const root = resolve(process.argv[2]);
const wasm = resolve(root, 'web/playground/src/wasm');
const {initSync, Playground} = await import(pathToFileURL(wasm + '/yu_playground.js'));
initSync({module: readFileSync(wasm + '/yu_playground_bg.wasm')});
const cases = JSON.parse(readFileSync(resolve(root, 'crates/yu-core/tests/fixtures/reference-member-selection.json'), 'utf8'));
const prefix = '// 日本語 🦋\n';
for (const {name, source, stdout, types, error, span} of cases) {
  const p = new Playground();
  const input = prefix + source;
  try {
    const r = JSON.parse(p.run(input));
    if (error) {
      const start = Buffer.byteLength(input.slice(0, input.lastIndexOf(span)));
      assert.equal(r.error?.message, error, name + ': ' + JSON.stringify(r));
      assert.equal(r.error.start, start, name);
      assert.equal(r.error.end, start + Buffer.byteLength(span), name);
      assert.equal(r.stdout, '', name);
    } else {
      assert.equal(r.error, null, name + ': ' + JSON.stringify(r.error));
      assert.equal(r.stdout, stdout, name);
      assert.deepEqual(r.types, types, name);
    }
  } finally {
    p.free();
  }
}

// A fresh call and a lexical capture both retain their checked owner
// after a failed edit. The diagnostic must name the edited selector.
for (const name of ['get', 'captured get']) {
  const fixture = cases.find(x => x.name === name);
  const input = prefix + fixture.source;
  const at = Buffer.byteLength(input.slice(0, input.indexOf('.get')));
  const p = new Playground();
  try {
    const before = JSON.parse(p.run(input));
    assert.equal(before.error, null);
    const bad = JSON.parse(p.run_edit(at + 1, at + 4, 'missing'));
    assert.equal(bad.error?.message, 'Unknown("missing")', name);
    assert.equal(bad.error.start, at, name);
    assert.equal(bad.error.end, at + '.missing'.length, name);
    assert.equal(bad.stdout, '', name);
    // Failed edits retain the last successful source.
    const after = JSON.parse(p.run_edit(at + 1, at + 4, 'get'));
    for (const k of ['error', 'stdout', 'types', 'roots']) {
      assert.deepEqual(after[k], before[k], name + ': ' + k);
    }
  } finally {
    p.free();
  }
}
console.log(`PASS ${cases.length} reference-member Playground cases and edit/restore`);
