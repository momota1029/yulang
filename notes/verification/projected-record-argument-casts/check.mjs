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
const nested = `struct uid {raw:int}
cast(x:uid): int = x.raw
my use_int(n:int)=n+1
my g p=(use_int p.a.x,p.a.x+1)
my r={a:{x:uid {raw:7},y:3},z:2}
`;
const nestedModule = moduleText.replaceAll('p.x', 'p.a.x');
const nestedCall = '\nmy r={a:{x:uid {raw:7},},z:2}\nsay: (g r,r.a.x.raw)';
const nestedSource = nested + 'say: (g r,r.a.x.raw)';
const cases = [
  ['two reads, source unchanged', common + 'say: (g r,r.x.raw)', '((8, 8), 7)'],
  ['alias', common + 'my s=r\nsay: (g s,r.x.raw)', '((8, 8), 7)'],
  ['indirect producer', common + 'my id x=x\nsay: (g (id r),r.x.raw)', '((8, 8), 7)'],
  ['return converted argument', common + 'my hold p=(use_int p.x,p.x+1,p)\nsay: (hold r,r.x.raw)', '((8, 8, {x: 7, y: "keep"}), 7)'],
  ['both fields converted', common + 'my pair p=(use_int p.x,use_int p.y)\nsay: pair {x:r.x,y:uid {raw:3}}', '(8, 4)'],
  ['callee alias', common + 'my a=g\nsay: a r', '(8, 8)'],
  ['converted result field', common + 'my hold p=(use_int p.x,p.x+1,p)\nmy q=hold r\nsay: q.2.x+2', '9'],
  ['converted result and original', common + 'my hold p=(use_int p.x,p.x+1,p)\nmy q=hold r\nsay: (q.2.x+2,r.x.raw)', '(9, 7)'],
  ['ordinary record result', common + 'my hold p=(use_int p.x,p.x+1,p)\nmy q=hold {x:2,y:3}\nsay: q.2.x+2', '4'],
  ['ordinary record keeps untouched field', common + 'my hold p=(use_int p.x,p.x+1,p)\nmy q=hold {x:2,y:3}\nsay: q.2.y', '3'],
  ['converted record keeps untouched field', common + 'my hold p=(use_int p.x,p.x+1,p)\nmy q=hold r\nsay: (q.2.x+2,q.2.y)', '(9, keep)'],
  ['nested record keeps untouched fields', nested + 'my read p=(use_int p.a.x,p)\nmy q=read r\nsay: (q.1.a.y,q.1.z)', '(3, 2)'],
  ['absent returned field is rejected', common + 'my hold p=(use_int p.x,p.x+1,p)\nmy q=hold r\nsay: q.2.absent', null],
  ['nominal result keeps its owner', common + 'struct R {x:int}\nmy hold p=(use_int p.x,p.x+1,p)\nmy use_r(p:R)=p.x\nmy q=hold (R {x:7})\nsay: (use_r q.2,q.2.x)', '(7, 7)'],
  ['record result is not a nominal value', common + 'struct R {x:int}\nmy hold p=(use_int p.x,p.x+1,p)\nmy use_r(p:R)=p.x\nmy q=hold r\nsay: use_r q.2', null],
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
  ['nested record, source unchanged', nestedSource, '((8, 8), 7)'],
  ['nested alias', nested + 'my s=r\nsay: (g s,r.a.x.raw)', '((8, 8), 7)'],
  ['nested siblings', nested + 'my h p=(use_int p.a.x,use_int p.b.y)\nsay: h {a:r.a,b:{y:uid {raw:3},}}', '(8, 4)'],
  ['two fields in nested record', nested + 'my h p=(use_int p.a.x,use_int p.a.y)\nsay: h {a:{x:r.a.x,y:uid {raw:3}}}', '(8, 4)'],
  ['three replayed levels', nested + 'my h p=(use_int p.a.b.x,p.a.b.x+1)\nsay: h {a:{b:r.a,},}', '(8, 8)'],
  ['nested and direct fields', nested + 'my h p=(use_int p.a.x,use_int p.b)\nsay: h {a:r.a,b:uid {raw:3}}', '(8, 4)'],
  ['nested wildcard imports', nestedModule + 'use ids::*' + nestedCall, '((8, 8), 7)'],
  ['nested named imports', nestedModule + 'use ids::{uid,g}' + nestedCall, null],
  ['nested caller rule', nestedModule + 'use ids::{uid,g}\ncast(x:uid): int=5' + nestedCall, '((6, 6), 7)'],
  ['nested two call scopes', nestedModule + '    pub inside()=g {a:{x:uid {raw:7},},z:2}\nuse ids::{uid,g,inside}\ncast(x:uid): int=5\nmy r={a:{x:uid {raw:7},},z:2}\nsay: (g r,inside(),r.a.x.raw)', '((6, 6), (8, 8), 7)'],
  ['nested nominal reader', nested + 'struct P {x:int}\nsay: g {a:P {x:7},}', '(8, 8)'],
  ['outer nominal reader', nested + 'struct P {a:{x:int}}\nsay: g (P {a:{x:7,}})', '(8, 8)'],
  ['nested nominal mismatch', nested + 'struct P {x:uid}\nsay: g {a:P {x:r.a.x},}', null],
  ['outer nominal mismatch', nested + 'struct P {a:{x:uid}}\nsay: g (P {a:{x:r.a.x,}})', null],
  ['nominal inner and castable sibling', nested + 'struct P {x:int}\nmy h p=(use_int p.a.x,use_int p.b)\nsay: h {a:P {x:7},b:uid {raw:3}}', '(8, 4)'],
  ['nominal inner mismatch and castable sibling', nested + 'struct P {x:uid}\nmy h p=(use_int p.a.x,use_int p.b)\nsay: h {a:P {x:r.a.x},b:uid {raw:3}}', null],
  ['nested invariant list', nested + 'my f (x:list int)=x\nmy h p=f p.a.x\nmy xs:list uid=[r.a.x]\nsay: h {a:{x:xs,},}', null],
  ['nested invariant reference', nested + 'my f (x:ref _ int)=x.get()\nmy h p=f p.a.x\nsay: {my $c=r.a.x; h {a:{x:&c,},}}', null],
  ['nested missing field', nested + 'say: g {a:{y:7,},}', null],
  ['nested incompatible field', nested + 'say: g {a:{x:"bad",},}', null],
  ['nested anonymous branch', nested + 'my choose b=if b: r else: {a:{x:2,y:3},z:2}\nsay: (g (choose true),g (choose false))', '((8, 8), (3, 3))'],
  ['anonymous branch within record', nested + 'my choose b={a:if b: r.a else: {x:2,y:3},z:2}\nsay: (g (choose true),g (choose false))', '((8, 8), (3, 3))'],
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
if (Playground && !failed) for (const source of [cases[0][1], nestedSource]) {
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
