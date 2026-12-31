import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';

const root = resolve(process.argv[2] ?? '.');
const dir = root + '/web/playground/src/wasm/';
const {initSync, Playground} = await import(pathToFileURL(dir + 'yu_playground.js'));
initSync({module: readFileSync(dir + 'yu_playground_bg.wasm')});

function fixture(name) {
  return readFileSync(new URL(name, import.meta.url), 'utf8');
}
function check(raw, expected) {
  const result = JSON.parse(raw);
  assert.equal(result.error, null);
  assert.equal(result.stdout, expected);
  return result;
}

for (const name of ['import', 'seeded']) {
  const p = new Playground();
  const source = fixture(name + '.yu');
  const expected = fixture(name + '.stdout');
  check(p.run(source), expected);
  if (name === 'seeded') {
    // Seed 42 selects the other row. Both runs must leave the initial state alone.
    const site = source.indexOf('41');
    assert.notEqual(site, -1);
    const offset = Buffer.byteLength(source.slice(0, site));
    const alt = '(705894, 1, [1, 0], [[2.0], [10.0]])\n(0, [0, 0], [[0.0], [10.0]])\n';
    check(p.run_edit(offset, offset + 2, '42'), alt);
    const fresh = new Playground();
    check(fresh.run(source.replace('41', '42')), alt);
    fresh.free();
    check(p.run_edit(offset, offset + 2, '41'), expected);
  }
  p.free();
}
console.log('PASS: import, seeded draw, seed edit, fresh comparison, restore');
