import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';

const dir = resolve(process.argv[2], 'web/playground/src/wasm');
const {initSync, Playground} = await import(pathToFileURL(dir + '/yu_playground.js'));
initSync({module: readFileSync(dir + '/yu_playground_bg.wasm')});
const cases = JSON.parse(readFileSync(new URL('./cases.json', import.meta.url), 'utf8'));
const preamble = '// 型 🦋\n';
for (const row of cases) {
  const marked = preamble + row.source;
  const source = marked.replace('«', '').replace('»', '');
  const p = new Playground();
  try {
    const result = JSON.parse(p.run(source));
    if ('stdout' in row) {
      assert.equal(result.error, null, row.name);
      assert.equal(result.stdout, row.stdout + '\n', row.name);
    } else {
      const start = Buffer.byteLength(marked.split('«')[0]);
      assert.equal(result.error?.message, 'Duplicate("x")', row.name);
      assert.equal(result.error.start, start, row.name);
      assert.equal(result.error.end, start + 1, row.name);
      assert.equal(result.stdout, '', row.name);
    }
  } finally {
    p.free();
  }
}

const source = preamble + 'my a=(:s {a:1,b:2})\nmy b=case a: :s {a:x,..y}->x, _->0\nsay b';
const start = Buffer.byteLength(source.slice(0, source.indexOf('..y') + 2));
const p = new Playground();
try {
  const initial = JSON.parse(p.run(source));
  assert.equal(initial.error, null);
  assert.equal(initial.stdout, '1\n');
  const edited = JSON.parse(p.run_edit(start, start + 1, 'x'));
  assert.equal(edited.error?.message, 'Duplicate("x")');
  assert.equal(edited.error.start, start);
  assert.equal(edited.error.end, start + 1);
  const restored = JSON.parse(p.run_edit(start, start + 1, 'y'));
  for (const key of ['error', 'stdout', 'types', 'roots']) {
    assert.deepEqual(restored[key], initial[key]);
  }
} finally {
  p.free();
}
console.log(`PASS ${cases.length} fresh Playground cases and edit/restore`);
