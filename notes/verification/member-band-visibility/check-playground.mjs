import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';

const root = resolve(process.argv[2] ?? '.');
const wasm = resolve(root, 'web/playground/src/wasm');
const api = await import(pathToFileURL(wasm + '/yu_playground.js'));
api.initSync({module: readFileSync(wasm + '/yu_playground_bg.wasm')});
const original = `our role secret 'a:
    pub a.readout: int
impl int: secret:
    our x.readout = 7
mod child:
    pub get x = x.readout
say: child::get 1
`;
const pg = new api.Playground();
const observed = json => {
  const {error, stdout, roots, types} = JSON.parse(json);
  assert.equal(error, null);
  return {stdout, roots, types};
};
const fresh = source => {
  const session = new api.Playground();
  try { return observed(session.run(source)); } finally { session.free(); }
};
try {
  const before = observed(pg.run(original));
  assert.equal(before.stdout, '7\n');
  // A private declaration at the band root still reaches its lexical child.
  const privateResult = observed(pg.run_edit(0, 3, 'my'));
  const privateSource = 'my' + original.slice(3);
  assert.equal(privateResult.stdout, '7\n');
  assert.deepEqual(privateResult, fresh(privateSource));
  const val = privateSource.indexOf('= 7') + 2;
  const changed = observed(pg.run_edit(val, val + 1, '8'));
  assert.equal(changed.stdout, '8\n');
  assert.deepEqual(changed, fresh(privateSource.replace('= 7', '= 8')));
  const restored = observed(pg.run_edit(val, val + 1, '7'));
  assert.deepEqual(restored, privateResult);
  assert.deepEqual(observed(pg.run_edit(0, 2, 'our')), before);
  console.log('Same-band implicit role: private ancestor, edited result and restoration passed.');
} finally {
  pg.free();
}
