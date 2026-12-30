import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';

const root = process.argv[2];
const {initSync, Playground} = await import(pathToFileURL(root + '/web/playground/src/wasm/yu_playground.js'));
initSync({module: readFileSync(root + '/web/playground/src/wasm/yu_playground_bg.wasm')});
const shape = "// 種 🦋\nstruct box 'a {v:'a}\n";
for (const [body, good, bad, label] of [
  ['our f(x:box int)=7\nsay 3', 'int', 'missing_type', 'Unknown("missing_type")'],
  ['our f(x)=x as box int\nsay 3', 'int', '(missing_type int)', 'Unknown("missing_type")'],
  ['our f(x:box (list int))=7\nsay 3', 'int', 'missing_type', 'Unknown("missing_type")'],
  ['our f(x)=x as box (array int)\nsay 3', 'int', 'missing_type', 'Unknown("missing_type")'],
  ['our f(x:box (box int))=7\nsay 3', 'int', 'missing_type', 'Unknown("missing_type")'],
  ['our f(x:box (bool,int))=7\nsay 3', 'int', 'missing_type', 'Unknown("missing_type")'],
  ['our f(x:box {a?:bool,a:int})=7\nsay 3', 'int', 'missing_type', 'Unknown("missing_type")'],
  ["our f(x:box 'a,y:()->['e] int)=7\nsay 3", "'a", "'e", 'InconsistentKinds '],
]) {
  const src = shape + body;
  const at = shape.length + body.indexOf(good);
  const start = Buffer.byteLength(src.slice(0, at));
  const p = new Playground(), original = JSON.parse(p.run(src));
  assert.equal(original.error, null, src);
  assert.equal(original.stdout, '3\n');
  const changed = src.slice(0, at) + bad + src.slice(at + good.length);
  const fresh = JSON.parse(new Playground().run(changed));
  const edited = JSON.parse(p.run_edit(start, start + Buffer.byteLength(good), bad));
  assert.deepEqual(edited.error, fresh.error, changed);
  assert.ok(edited.error.message.startsWith(label), changed);
  const site = Buffer.from(changed).subarray(edited.error.start, edited.error.end).toString();
  assert.equal(site, label.startsWith('Unknown') ? 'missing_type' : "'e");
  assert.equal(edited.stdout, ''); assert.deepEqual(edited.roots, []);
  // A rejected compilation does not commit its edit. Restore against
  // the last successful input, not the rejected replacement.
  const restored = JSON.parse(p.run_edit(start, start + Buffer.byteLength(good), good));
  assert.equal(restored.error, null, src);
  for (const k of ['stdout','roots','types']) assert.deepEqual(restored[k], original[k], src);
}
console.log('PASS direct value argument Playground full/edit/restore');
