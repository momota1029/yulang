import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';

const root = process.argv[2];
const {initSync, Playground} = await import(pathToFileURL(root+'/web/playground/src/wasm/yu_playground.js'));
initSync({module:readFileSync(root+'/web/playground/src/wasm/yu_playground_bg.wasm')});
const cases = JSON.parse(readFileSync(new URL('./cases.json', import.meta.url), 'utf8'));
let runs = 0;
for (const c of cases.filter(c => c.web)) {
  const target = '// 型を編集 🦋\n' + c.header + '\n' + c.entry;
  const p = new Playground();
  if (!c.expect.includes('/')) {
    const got = JSON.parse(p.run(target));
    assert.equal(got.error, null, c.name);
    assert.equal(got.stdout, c.name === 'distinct names' ? '1\n' : '3\n', c.name);
  } else {
    const [earlier,later] = c.expect.split('/');
    const offset = pos => Buffer.byteLength(target.slice(0,pos));
    const first = offset(target.indexOf("'e"));
    const second = offset(target.lastIndexOf("'e"));
    const at = earlier === 'Type' ? first : second;
    const bytes = Buffer.from(target);
    const good = Buffer.concat([bytes.subarray(0,at), Buffer.from("'z"), bytes.subarray(at+2)]).toString();
    const before = JSON.parse(p.run(good));
    assert.equal(before.error, null, c.name);
    const edited = JSON.parse(p.run_edit(at,at+2,"'e"));
    const fresh = JSON.parse(new Playground().run(target));
    assert.deepEqual(edited.error, fresh.error, c.name);
    assert.equal(edited.error?.message, `InconsistentKinds { expected: "${later}", actual: "${earlier}", first: ${first}..${first+2} }`, c.name);
    assert.deepEqual([edited.error.start,edited.error.end,edited.stdout,edited.roots],[second,second+2,'',[]], c.name);
    // A distinct valid replacement also exercises actual successful recompilation.
    const recovered = Buffer.concat([bytes.subarray(0,at), Buffer.from("'w"), bytes.subarray(at+2)]).toString();
    const restored = JSON.parse(p.run_edit(at,at+2,"'w"));
    const direct = JSON.parse(new Playground().run(recovered));
    assert.equal(restored.error, null, c.name);
    assert.deepEqual([restored.stdout,restored.roots,restored.types],[direct.stdout,direct.roots,direct.types], c.name);
    assert.equal(restored.stdout, before.stdout, c.name);
  }
  ++runs;
}
console.log(`PASS: ${runs} Playground cases`);
