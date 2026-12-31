import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';

assert.ok(process.argv[2], 'usage: node check-playground.mjs <checkout>');
const root = resolve(process.argv[2]);
const wasm = resolve(root, 'web/playground/src/wasm');
const {initSync, Playground} = await import(pathToFileURL(wasm + '/yu_playground.js'));
initSync({module: readFileSync(wasm + '/yu_playground_bg.wasm')});
const cases = JSON.parse(readFileSync(resolve(root, 'crates/yu-core/tests/fixtures/grouped-arrow-formals.json'), 'utf8'));
for (const {name, source, arrow, stdout, types, error} of cases) {
  for (const ty of [arrow, '(' + arrow + ')', '((' + arrow + '))']) {
    const p = new Playground();
    const input = source.replace('FORMAL', ty);
    try {
      const r = JSON.parse(p.run(input));
      if (error) {
        assert.equal(r.error?.message, error, name + ': ' + input);
        assert.equal(r.stdout, '', name);
      } else {
        assert.equal(r.error, null, name + ': ' + JSON.stringify(r.error));
        assert.equal(r.stdout, stdout, name + ': ' + input);
        assert.deepEqual(r.types, types, name + ': ' + input);
      }
    } finally {
      p.free();
    }
  }
}

// Editing only the enclosing parentheses must preserve the type and
// permission boundary, including when the original type is restored.
const fixture = cases.find(x => x.name === 'named grant');
const input = fixture.source.replace('FORMAL', fixture.arrow);
const at = Buffer.byteLength(input.slice(0, input.indexOf(fixture.arrow)));
const len = Buffer.byteLength(fixture.arrow);
const grouped = '(' + fixture.arrow + ')';
const p = new Playground();
try {
  const initial = JSON.parse(p.run(input));
  assert.equal(initial.error, null);
  const changed = JSON.parse(p.run_edit(at, at + len, grouped));
  for (const key of ['error', 'stdout', 'types', 'roots']) {
    assert.deepEqual(changed[key], initial[key], key);
  }
  const restored = JSON.parse(p.run_edit(at, at + Buffer.byteLength(grouped), fixture.arrow));
  for (const key of ['error', 'stdout', 'types', 'roots']) {
    assert.deepEqual(restored[key], initial[key], key);
  }
} finally {
  p.free();
}
console.log(`PASS ${3 * cases.length} grouped-arrow Playground cases and edit/restore`);
