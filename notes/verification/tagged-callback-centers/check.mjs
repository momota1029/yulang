import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {spawnSync} from 'node:child_process';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';

const [mode, path] = process.argv.slice(2);
assert.ok(['cli','playground'].includes(mode) && path);
const prefix = '// 型の照合 🦋\n';
let api;
if (mode === 'playground') {
  const dir = resolve(path, 'web/playground/src/wasm');
  api = await import(pathToFileURL(dir + '/yu_playground.js'));
  api.initSync({module: readFileSync(dir + '/yu_playground_bg.wasm')});
}
function check(source) {
  source = prefix + source;
  if (api) {
    const p = new api.Playground();
    try { const r = JSON.parse(p.run(source)); return {
      error: r.error && [r.error.message,r.error.start,r.error.end],
      stdout: r.stdout, roots: r.roots, types:r.types,
    }; } finally {p.free();}
  }
  const run = args => {
    const r=spawnSync(resolve(path),[...args,'-'],{input:source,encoding:'utf8',timeout:30000,
      env:{...process.env,YUAMI_CACHE:'off',YULANG_CACHE:'off'}});
    assert.ifError(r.error);
    if (r.status === 0) {assert.equal(r.stderr,''); return {stdout:r.stdout};}
    assert.equal(r.status,1);
    const m=r.stderr.match(/^<stdin>\.yu:(\d+)\.\.(\d+): (.*)$/m);
    assert.ok(m,r.stderr);
    assert.equal(r.stdout,'');
    return {error:[m[3],Number(m[1]),Number(m[2])]};
  };
  const type=run(['check','--types-full']), value=run(['run','--host','mock-server']);
  assert.deepEqual(type.error,value.error,source);
  return {...value,types:type.stdout};
}
const results = [];
for (const [head, neutral] of [['list','node'],['array','thing']]) {
  for (const body of ['7','case xs[0]: :f f -> f()']) {
    const source = name => `struct ${name} 'a {v:'a}\nmy take(xs:${name} (:f (() -> int)))=${body}\nsay:take([:f (\\() -> 7)])`;
    const control=check(source(neutral));
    assert.ok(control.error,source(neutral));
    const bad=check(source(head));
    assert.deepEqual(bad.error,control.error,source(head));
    results.push({source:source(head),...bad});
  }
}
const ask = `pub act ask:
    our get: () -> int
my inside(a:[ask] _) = catch a: ask::get(), k -> k 1
my outside(a:[ask] _) = catch a: ask::get(), k -> k 42
my emit() = ask::get()`;
for (const [declaration,head] of [['','list'],['','array'],["struct list 'a {v:'a}\n",'std::data::list::list']]) {
  const source = declaration+ask+`
my permitted(xs:${head} (:f (() -> [ask] int))) = case xs[0]: :f f -> inside (f())
my protected(xs:${head} (:f (() -> int))) = case xs[0]: :f f -> inside (f())
say: outside (permitted [:f emit])
say: outside (protected [:f emit])`;
  const r=check(source);
  assert.ok(!r.error,JSON.stringify(r));
  assert.equal(r.stdout,'1\n42\n',source);
  results.push({source,...r});
}
// The caller has a declaration with the same spelling; the exported
// function's annotation must still be resolved where it was written.
const linked=`mod reader:
    pub take(xs:std::data::list::list (:f (() -> int))) = case xs[0]: :f f -> f()
struct list 'a {v:'a}
say: reader::take ([:f (\\() -> 7)])`;
const l=check(linked);
assert.ok(!l.error,JSON.stringify(l));
assert.equal(l.stdout,'7\n');
results.push({source:linked,...l});
const caller = `my take(xs:list (:f (() -> int)))=case xs[0]: :f f -> f()
mod nested:
    struct list 'a {v:'a}
    pub f() = take([:f (\\() -> 7)])
say:nested::f()`;
const nested=check(caller);
assert.ok(!nested.error,JSON.stringify(nested));
assert.equal(nested.stdout,'7\n');
results.push({source:caller,...nested});
const moduleSource = name=>`mod shadow:
    struct ${name} 'a {v:'a}
    pub take(xs:${name} (:f (() -> int)))=7
say:shadow::take([:f (\\() -> 7)])`;
const nominal=check(moduleSource('node'));
const shadowed=check(moduleSource('list'));
assert.ok(nominal.error);
assert.deepEqual(shadowed.error,nominal.error);
results.push({source:moduleSource('list'),...shadowed});
console.log(JSON.stringify(results,null,2));
