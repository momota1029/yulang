import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
const root = process.argv[2];
const {initSync, Playground} = await import(pathToFileURL(root + '/web/playground/src/wasm/yu_playground.js'));
initSync({module:readFileSync(root + '/web/playground/src/wasm/yu_playground_bg.wasm')});
const cases = JSON.parse(readFileSync(new URL('./cases.json', import.meta.url)));
for (const [label, decl, good] of cases) {
  const src = '// 型 🦋\n' + decl + '\nsay 3\n';
  const result = JSON.parse(new Playground().run(src));
  if (good) {
    assert.equal(result.error, null, label);
    assert.equal(result.stdout, '3\n', label);
  } else {
    assert.match(result.error?.message ?? '', /InconsistentKinds/, label);
    assert.equal(result.stdout, '', label);
    assert.deepEqual(result.roots, [], label);
  }
}
const original = "// 型 🦋\nstruct demo 'e {arg:'x -> 'x,run:()->['e] int}\nsay 3\n";
const p = new Playground(), result = JSON.parse(p.run(original));
assert.equal(result.error,null);
const start = Buffer.byteLength(original.slice(0, original.indexOf("'x")));
const bad = JSON.parse(p.run_edit(start, start+2, "'e"));
const fresh = JSON.parse(new Playground().run(original.replace("'x","'e")));
assert.deepEqual(bad.error,fresh.error);
assert.match(bad.error.message,/InconsistentKinds/);
assert.equal(bad.stdout,'');
assert.deepEqual(bad.roots,[]);
const restored = JSON.parse(p.run_edit(start,start+2,"'x"));
for (const key of ['error','stdout','roots','types']) assert.deepEqual(restored[key],result[key]);
console.log('PASS structure field kind Playground full/edit/restore');
