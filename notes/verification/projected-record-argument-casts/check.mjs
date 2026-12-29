import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {spawnSync} from 'node:child_process';
import {pathToFileURL} from 'node:url';

const [mode, path] = process.argv.slice(2);
assert.ok(['cli', 'playground'].includes(mode) && path, 'usage: node check.mjs cli <yuami> | playground <checkout>');
const common = `struct uid {raw:int}
cast(x:uid): int = x.raw
my use_int(n:int) = n + 1
my g p = (use_int p.x, p.x + 1)
my r = {x:uid {raw:7}, y:"keep"}
`;
const moduleText = `mod ids:
    our struct uid {raw:int}
    our cast(x:uid): int = x.raw
    my use_int(n:int) = n + 1
    our g p = (use_int p.x, p.x + 1)
`;
const call = '\nmy r = {x:uid {raw:7}, y:2}\nsay: (g r,r.x.raw)';
const cases = [
  ['two reads, source unchanged', common + 'say: (g r,r.x.raw)', '((8, 8), 7)'],
  ['alias', common + 'my s=r\nsay: (g s,r.x.raw)', '((8, 8), 7)'],
  ['indirect producer', common + 'my id x=x\nsay: (g (id r),r.x.raw)', '((8, 8), 7)'],
  ['return converted argument', common + 'my hold p=(use_int p.x,p.x+1,p)\nsay: (hold r,r.x.raw)', '((8, 8, {x: 7, y: "keep"}), 7)'],
  ['both fields converted', common + 'my pair p=(use_int p.x,use_int p.y)\nsay: pair {x:r.x,y:uid {raw:3}}', '(8, 4)'],
  ['callee alias', common + 'my a=g\nsay: a r', '(8, 8)'],
  ['converted result field', common + 'my hold p=(use_int p.x,p.x+1,p)\nmy q=hold r\nsay: q.2.x+2', '9'],
  ['two call scopes', moduleText + '    pub inside()=g {x:uid {raw:7},y:2}\nuse ids::{uid,g,inside}\ncast(x:uid): int=5\nmy r={x:uid {raw:7},y:2}\nsay: (g r,inside(),r.x.raw)', '((6, 6), (8, 8), 7)'],
  ['star import', moduleText + 'use ids::*' + call, '((8, 8), 7)'],
  ['named imports do not open casts', moduleText + 'use ids::{uid,g}' + call, null],
  ['caller rule', moduleText + 'use ids::{uid,g}\ncast(x:uid): int=5' + call, '((6, 6), 7)'],
  ['nominal reader', common + 'struct point {x:int,y:int}\nsay: g (point {x:7,y:2})', '(8, 8)'],
  ['no cast on nominal fields', common + 'struct box {x:uid}\nsay: g (box {x:uid {raw:7}})', null],
  ['missing field', common + 'say: g {z:7,}', null],
  ['no compatible rule', common + 'say: g {x:"bad",}', null],
  ['invariant reference', common + 'my use_ref(q:ref _ int)=q.get()\nmy read p=use_ref p.x\nsay: {my $cell=uid {raw:7};read {x:&cell,}}', null],
  ['invariant list', common + 'my ints(xs:list int)=xs\nmy read p=ints p.x\nmy xs:list uid=[uid {raw:7}]\nsay: read {x:xs,}', null],
];

let Playground;
if (mode === 'playground') {
  const wasm = resolve(path, 'web/playground/src/wasm');
  const api = await import(pathToFileURL(wasm + '/yu_playground.js'));
  api.initSync({module:readFileSync(wasm + '/yu_playground_bg.wasm')});
  Playground = api.Playground;
}

let failed = 0;
for (const [name, source, output] of cases) {
  try {
    if (mode === 'cli') {
      for (const args of [['check', '--types-full'], ['run', '--print-roots']]) {
        const p = spawnSync(resolve(path), [...args, '-'], {
          input:source, encoding:'utf8', env:{...process.env, YULANG_CACHE:'off'}, timeout:30_000
        });
        if (p.error) throw p.error;
        assert.equal(p.status, output === null ? 1 : 0, p.stderr);
        if (output === null) {
          assert.match(p.stderr, args[0] === 'check' ? /InconsistentTypes/ : /compile error|InconsistentTypes/);
          assert.equal(p.stdout, '');
        } else if (args[0] === 'run') {
          assert.equal(p.stdout, output + '\nrun roots [()]\n');
        }
      }
    } else {
      const p = new Playground();
      try {
        const r = JSON.parse(p.run(source));
        if (output === null) {
          assert.equal(r.error?.message, 'InconsistentTypes');
          assert.equal(r.stdout, '');
        } else {
          assert.equal(r.error, null, JSON.stringify(r.error));
          assert.equal(r.stdout, output + '\n');
        }
      } finally { p.free(); }
    }
  } catch (e) { console.error(name + ': ' + e.message); ++failed; }
}
if (Playground && !failed) {
  const source = cases[0][1];
  const at = source.indexOf('raw:7') + 4;
  const p = new Playground();
  const fresh = code => {
    const q = new Playground();
    try { return JSON.parse(q.run(code)); } finally { q.free(); }
  };
  try {
    const original = JSON.parse(p.run(source));
    const malformed = JSON.parse(p.run_edit(at, at + 1, '"wrong"'));
    assert.ok(malformed.error);
    assert.deepEqual(malformed.error, fresh(source.replace('raw:7', 'raw:"wrong"')).error);
    const edited = JSON.parse(p.run_edit(at, at + 1, '9'));
    assert.equal(edited.error, null);
    assert.equal(edited.stdout, '((10, 10), 9)\n');
    const restored = JSON.parse(p.run_edit(at, at + 1, '7'));
    for (const k of ['error','stdout','types','roots']) assert.deepEqual(restored[k], original[k]);
  } finally { p.free(); }
}
if (failed) process.exitCode = 1;
console.log(`${mode}: ${cases.length - failed}/${cases.length}`);
