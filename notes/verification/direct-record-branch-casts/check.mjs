import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {spawnSync} from 'node:child_process';
import {pathToFileURL} from 'node:url';

const [mode, path] = process.argv.slice(2);
assert.ok(['cli', 'playground'].includes(mode) && path,
  'usage: node check.mjs cli <yuami> | playground <checkout>');
const prefix = `struct uid {raw:int}
struct R {x:int,y:int}
struct Bad {x:uid,y:int}
cast(x:uid): int=x.raw
my use_int(n:int)=n+1
my u=uid {raw:7}
my g p=(use_int p.x,p.x+1)
my r={x:u,y:3}
my s={x:2,y:3}
`;
const moduleText = `mod ids:
    our struct uid {raw:int}
    our cast(x:uid): int=x.raw
    my use_int(n:int)=n+1
    our g p=(use_int p.x,p.x+1)
`;
const moduleCall = '\nmy r={x:uid {raw:7},y:3}\nmy s={x:2,y:3}\nsay: (g (if true: r else: s),g (if false: r else: s),r.x.raw)';
const cases = [
  ['both arms', prefix + 'say: (g (if true: r else: s),g (if false: r else: s),r.x.raw)', '((8, 8), (3, 3), 7)'],
  ['C-style', prefix + 'say: g(if true: r else: s)', '(8, 8)'],
  ['literal arms', prefix + 'say: g (if true: {x:u,y:3} else: {x:2,y:3})', '(8, 8)'],
  ['same record', prefix + 'say: g (if true: r else: r)', '(8, 8)'],
  ['no conversion', prefix + 'say: g (if true: s else: s)', '(3, 3)'],
  ['different widths', prefix + 'say: g (if true: r else: {x:2,z:3})', '(8, 8)'],
  ['return converted value', prefix + 'my hold p=(use_int p.x,p.x+1,p)\nmy q=hold (if true: r else: s)\nsay: (q.2.x+2,r.x.raw)', '(9, 7)'],
  ['return converted value with common width', prefix + 'my hold p=(use_int p.x,p.x+1,p)\nmy q=hold (if true: r else: s)\nsay: (q.2.x+2,q.2.y)', '(9, 3)'],
  ['return other arm with common width', prefix + 'my hold p=(use_int p.x,p.x+1,p)\nmy q=hold (if false: r else: s)\nsay: (q.2.x+2,q.2.y)', '(4, 3)'],
  ['return noncommon width is rejected', prefix + 'my hold p=(use_int p.x,p.x+1,p)\nmy q=hold (if true: r else: {x:2,z:3})\nsay: q.2.y', null],
  ['same nominal owner', prefix + 'say: g (if true: R {x:7,y:3} else: R {x:2,y:3})', '(8, 8)'],
  ['open record receiver keeps ordinary inference', prefix + 'my wrap p=(p.y,g (if true: p else: s))\nsay: wrap {x:7,y:4}', '(4, (8, 8))'],
  ['open nominal receiver selects its own fields', prefix + 'my wrap p=(p.y,g (if true: p else: p))\nsay: wrap (R {x:7,y:3})', '(3, (8, 8))'],
  // The merged baseline and the first repair both diagnose this
  // unchanged nominal/anonymous mismatch at the unresolved field x.
  ['open receiver does not turn nominal into record', prefix + 'my wrap p=(p.y,g (if true: p else: s))\nsay: wrap (R {x:7,y:3})', null, 'Unknown("x")'],
  ['mixed nominal and anonymous', prefix + 'say: g (if true: r else: R {x:2,y:3})', null],
  ['nominal incompatible field', prefix + 'say: g (if true: Bad {x:u,y:3} else: Bad {x:u,y:2})', null],
  ['incompatible field', prefix + 'say: g (if true: r else: {x:"bad",y:3})', null],
  ['missing field', prefix + 'say: g (if true: r else: {z:2,y:3})', null],
  ['reference field', prefix + 'say: {my $q=u; g (if true: r else: {x:&q,y:3})}', null],
  ['caller imports conversion', moduleText + 'use ids::*' + moduleCall, '((8, 8), (3, 3), 7)'],
  ['caller omits conversion', moduleText + 'use ids::{uid,g}' + moduleCall, null],
  ['caller overrides conversion', moduleText + 'use ids::{uid,g}\ncast(x:uid): int=5' + moduleCall, '((6, 6), (3, 3), 7)'],
  ['callback domain and lexical scope unchanged', `struct U {raw:int}
my u=U {raw:7}
my us:list U=[u,U {raw:8}]
my inc(n:int)=n+1
my use(f:U -> int)=f u
cast(x:U): int=x.raw+100
mod a:
    cast(x:U): int=x.raw+10
    pub f()=(us.map inc,us.map (\\(x:int) -> x+1),use inc)
say: (a::f(),us.map inc,us[0].raw)`, '(([18, 19], [18, 19], 18), [108, 109], 7)'],
  ['captured read keeps actual item width', `struct U {raw:int}
cast(x:U): int=x.raw
enum B = red int | end
my build i={id:i,x:B::red i}
my v:list {id:int,x:B}=[build 1,build 2]
my $w=v
my get i =
    my f() = case $w[i].x: B::red n -> n, B::end -> 0
    f()
say: (get 0,get 1)`, '(1, 2)'],
];

let Playground;
if (mode === 'playground') {
  const wasm = resolve(path, 'web/playground/src/wasm');
  const api = await import(pathToFileURL(wasm + '/yu_playground.js'));
  api.initSync({module:readFileSync(wasm + '/yu_playground_bg.wasm')});
  Playground = api.Playground;
}
let failed = 0;
for (const [name, source, output, diagnostic] of cases) {
  try {
    if (mode === 'cli') {
      for (const args of [['check', '--types-full'], ['run', '--print-roots']]) {
        const p = spawnSync(resolve(path), [...args, '-'], {
          input:source, encoding:'utf8', env:{...process.env, YULANG_CACHE:'off'}, timeout:30_000,
        });
        if (p.error) throw p.error;
        assert.equal(p.status, output === null ? 1 : 0, p.stderr);
        if (output === null) {
          if (diagnostic) {
            assert.ok(p.stderr.includes(diagnostic), p.stderr);
          } else {
            assert.match(p.stderr, args[0] === 'check' ? /InconsistentTypes/ : /compile error|InconsistentTypes/);
          }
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
          assert.equal(r.error?.message, diagnostic ?? 'InconsistentTypes', JSON.stringify(r.error));
          assert.equal(r.stdout, '');
        } else {
          assert.equal(r.error, null, JSON.stringify(r.error));
          assert.equal(r.stdout, output + '\n');
        }
      } finally { p.free(); }
    }
  } catch(e) { console.error(name + ': ' + e.message); ++failed; }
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
    const bad = JSON.parse(p.run_edit(at, at + 1, '"bad"'));
    assert.ok(bad.error);
    assert.deepEqual(bad.error, fresh(source.replace('raw:7', 'raw:"bad"')).error);
    const edited = JSON.parse(p.run_edit(at, at + 1, '9'));
    assert.equal(edited.error, null);
    assert.equal(edited.stdout, '((10, 10), (3, 3), 9)\n');
    const restored = JSON.parse(p.run_edit(at, at + 1, '7'));
    for (const k of ['error','stdout','types','roots']) assert.deepEqual(restored[k], original[k]);
  } finally { p.free(); }
}
if (failed) process.exitCode = 1;
console.log(`${mode}: ${cases.length - failed}/${cases.length}`);
