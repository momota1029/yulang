import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { spawnSync } from 'node:child_process';
import { pathToFileURL } from 'node:url';

const [mode, path, fixture] = process.argv.slice(2);
assert.ok(['cli', 'playground'].includes(mode) && path,
  'usage: node check-centers.mjs cli <yuami> | playground <checkout>');
const cases = (fixture ? [fixture] : ['reference-sequence-heads', 'lexical-type-centers', 'lexical-nominal-and-dense']).flatMap(name =>
  JSON.parse(readFileSync(new URL(`../../../crates/yu-core/tests/fixtures/${name}.json`, import.meta.url), 'utf8')));
const prefix = '// 型の照合 🦋\n';
let Playground;
if (mode === 'playground') {
  const dir = resolve(path, 'web/playground/src/wasm');
  const api = await import(pathToFileURL(dir + '/yu_playground.js'));
  api.initSync({module: readFileSync(dir + '/yu_playground_bg.wasm')});
  Playground = api.Playground;
}

for (const c of cases) {
  const source = prefix + c.source;
  let start, end;
  if (c.error) {
    assert.ok(source.includes(c.span), c.name);
    start = Buffer.byteLength(source.slice(0, source.lastIndexOf(c.span)));
    end = start + Buffer.byteLength(c.span);
  }
  if (!c.error) assert.equal(c.types.some(([, ty]) => ty === null), c.status === 'deferred', c.name);
  if (mode === 'cli') {
    for (const args of [['check', '--types-full'], ['run', '--host', 'mock-server']]) {
      const r = spawnSync(resolve(path), [...args, '-'], {input: source, encoding: 'utf8',
        timeout: 30000, env: {...process.env, YUAMI_CACHE: 'off', YULANG_CACHE: 'off'}});
      assert.ifError(r.error);
      assert.equal(r.status, c.error ? 1 : 0, c.name + ': ' + r.stderr);
      if (c.error) {
        assert.equal(r.stdout, '', c.name);
        if (c.shape_detail) {
          const expected = args[0] === 'check'
            ? `detail: ${c.shape_detail}\n<stdin>.yu:${start}..${end}: ${c.error}\n`
            : `compile error [yulang.lowering]: source has lowering errors\n  detail: ${c.shape_detail}\n  hint: run \`yuami check\` to see source ranges before running\n`;
          assert.equal(r.stderr, expected, c.name);
        } else {
          assert.equal(r.stderr.split('\n')[0], `<stdin>.yu:${start}..${end}: ${c.error}`, c.name);
        }
      } else {
        assert.equal(r.stderr, '', c.name);
        const types = c.types.map(([name, ty]) => `${name}: ${ty ?? '…'}\n`).join('');
        assert.equal(r.stdout, args[0] === 'check' ? types : c.stdout, c.name);
      }
    }
  } else {
    const p = new Playground();
    try {
      const r = JSON.parse(p.run(source));
      if (c.error) {
        assert.equal(r.error?.message, c.error, c.name);
        assert.equal(r.error.start, start, c.name);
        assert.equal(r.error.end, end, c.name);
        assert.equal(r.stdout, '', c.name);
        assert.deepEqual(r.roots, [], c.name);
      } else {
        assert.equal(r.error, null, c.name);
        assert.deepEqual(r.types, c.types, c.name);
        assert.equal(r.stdout, c.stdout, c.name);
      }
    } finally { p.free(); }
  }
}
// Editing a qualified head must not retain its old standard identity.
if (Playground && cases.some(c => c.name === 'qualified under list')) {
  const c = cases.find(c => c.name === 'qualified under list');
  const source = prefix + c.source;
  const qualifier = 'std::data::list::';
  const start = Buffer.byteLength(source.slice(0, source.indexOf(qualifier)));
  const p = new Playground();
  try {
    const before = JSON.parse(p.run(source));
    assert.equal(before.error, null);
    const bad = JSON.parse(p.run_edit(start, start + qualifier.length, ''));
    assert.equal(bad.error?.message, 'Unsupported(TypeExpression)');
    assert.equal(bad.stdout, '');
    // A rejected edit leaves the last accepted source in place.
    const restored = JSON.parse(p.run_edit(start, start + qualifier.length, qualifier));
    for (const field of ['error', 'stdout', 'types', 'roots']) {
      assert.deepEqual(restored[field], before[field]);
    }
  } finally { p.free(); }
}
const deferred = cases.filter(c => c.status === 'deferred').length;
console.log(`${mode}: ${cases.length - deferred} lexical type-center cases plus ${deferred} deferred-scheme controls passed`);
