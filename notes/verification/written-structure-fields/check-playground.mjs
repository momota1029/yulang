import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';

const dir = resolve(process.argv[2], 'web/playground/src/wasm');
const {initSync, Playground} = await import(pathToFileURL(dir + '/yu_playground.js'));
initSync({module: readFileSync(dir + '/yu_playground_bg.wasm')});
const cases = JSON.parse(readFileSync(new URL('./cases.json', import.meta.url), 'utf8'));
const prefix = '// 型 🦋\n';
function missing(result, start, name) {
  assert.equal(result.error?.message, 'Unknown("missing")', name);
  assert.equal(result.error.start, start, name);
  assert.equal(result.error.end, start + '.missing'.length, name);
  assert.equal(result.stdout, '', name);
}
for (const row of cases) {
  const source = prefix + row.source;
  const p = new Playground();
  try {
    const result = JSON.parse(p.run(source));
    if (row.missing) {
      missing(result, Buffer.byteLength(source.split('.missing')[0]), row.name);
    } else {
      assert.equal(result.error, null, row.name);
      assert.equal(result.stdout, row.stdout, row.name);
      if (row.name.startsWith('captured ')) {
        const expected = row.types.trimEnd().split('\n').map(line => {
          const split = line.indexOf(': ');
          return [line.slice(0, split), line.slice(split + 2)];
        });
        assert.deepEqual(result.types, expected, row.name);
      }
    }
  } finally {
    p.free();
  }
}

for (const body of ['b.x', '\\()->b.x']) {
  const source = prefix + `struct point {x:int}\npub pick(b:point)=${body}\nsay: 2`;
  const dot = Buffer.byteLength(source.slice(0, source.indexOf('.x')));
  const p = new Playground();
  try {
    const initial = JSON.parse(p.run(source));
    assert.equal(initial.error, null);
    assert.equal(initial.stdout, '2\n');
    missing(JSON.parse(p.run_edit(dot + 1, dot + 2, 'missing')), dot, 'edit: ' + body);
    // A rejected edit does not replace the last successfully compiled source.
    const restored = JSON.parse(p.run_edit(dot + 1, dot + 2, 'x'));
    for (const key of ['error', 'stdout', 'types', 'roots']) {
      assert.deepEqual(restored[key], initial[key]);
    }
  } finally {
    p.free();
  }
}
console.log(`PASS ${cases.length} Playground cases and edit/restore`);
