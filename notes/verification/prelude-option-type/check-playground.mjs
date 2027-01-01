import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';

const wasm = resolve(process.argv[2], 'web/playground/src/wasm');
const {initSync, Playground} = await import(pathToFileURL(wasm + '/yu_playground.js'));
initSync({module: readFileSync(wasm + '/yu_playground_bg.wasm')});
const cases = JSON.parse(readFileSync(new URL('./cases.json', import.meta.url)));
for (const c of cases) {
  const r = JSON.parse(new Playground().run(c.source + '\n'));
  if (c.error) {
    assert.ok(r.error?.message.includes(c.error), c.label+': '+JSON.stringify(r.error));
    assert.equal(r.stdout, '', c.label);
    assert.deepEqual(r.roots, [], c.label);
  } else {
    assert.equal(r.error, null, c.label);
    assert.equal(r.stdout, c.stdout, c.label);
    assert.deepEqual(Object.fromEntries(r.types.filter(([,v]) => v !== null)), c.types, c.label);
  }
}
const sample = cases.find(c => c.label === 'prelude').source + '\n';
const session = new Playground();
const before = JSON.parse(session.run(sample));
const start = Buffer.byteLength(sample.slice(0,sample.indexOf('7')));
const edited = JSON.parse(session.run_edit(start,start+1,'8'));
const fresh = JSON.parse(new Playground().run(sample.replace('7','8')));
assert.equal(edited.stdout, 'just 8\nnil\n');
const restored = JSON.parse(session.run_edit(start,start+1,'7'));
for (const key of ['types','roots','stdout','error']) {
  assert.deepEqual(edited[key],fresh[key]);
  assert.deepEqual(restored[key],before[key]);
}
console.log('PASS option annotations and Playground edit/restore');
