import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
const root = process.argv[2];
const {initSync, Playground} = await import(pathToFileURL(root + '/web/playground/src/wasm/yu_playground.js'));
initSync({module:readFileSync(root + '/web/playground/src/wasm/yu_playground_bg.wasm')});
const cases = JSON.parse(readFileSync(new URL('./cases.json', import.meta.url)));
for (const test of cases) {
  const r = JSON.parse(new Playground().run(test.source + '\n'));
  if (test.reject) {
    assert.ok(r.error, test.label);
    assert.equal(r.stdout, '', test.label);
    assert.deepEqual(r.roots, [], test.label);
  } else {
    assert.equal(r.error, null, test.label);
    assert.equal(r.stdout, test.stdout, test.label);
    const types = new Map(r.types);
    for (const [k,v] of Object.entries(test.types ?? {})) assert.equal(types.get(k),v,test.label);
    for (const [,v] of types) assert.ok(v && !v.includes('…'), test.label);
  }
}
const sample = cases[0].source + '\n';
const p = new Playground();
const original = JSON.parse(p.run(sample));
const at = Buffer.byteLength(sample.slice(0,sample.lastIndexOf('right:2') + 'right:'.length));
const rejected = JSON.parse(p.run_edit(at,at+1,'false'));
assert.ok(rejected.error);
assert.deepEqual(rejected.error,JSON.parse(new Playground().run(sample.replace('right:2','right:false'))).error);
// A rejected compilation does not commit the edit.
const edited=JSON.parse(p.run_edit(at,at+1,'3'));
const freshEdited=JSON.parse(new Playground().run(sample.replace('right:2','right:3')));
assert.equal(edited.error,null);
for(const k of ['error','stdout','roots','types']) assert.deepEqual(edited[k],freshEdited[k]);
const restored=JSON.parse(p.run_edit(at,at+1,'2'));
for(const k of ['error','stdout','roots','types']) assert.deepEqual(restored[k],original[k]);
console.log('PASS mixed nominal Playground checks and edit/restore');
