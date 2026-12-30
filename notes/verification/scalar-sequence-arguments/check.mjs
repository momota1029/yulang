import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {spawnSync} from 'node:child_process';
import {pathToFileURL} from 'node:url';

const [mode, path] = process.argv.slice(2);
assert.ok(['cli', 'playground'].includes(mode) && path,
  'usage: node check.mjs cli <yuami> | playground <checkout>');

const box = "struct box 'a {v:'a}\n";
const cases = [];
for (const [alias, annotation, requiredArray] of [
  ['', 'box (list int)', false],
  ['', 'box (array int)', true],
  ['type items=list int\n', 'box items', false],
  ['type items=array int\n', 'box items', true],
]) {
  for (const [kind, value, isArray, matching] of [
    ['list int', '[7]', false, true],
    ['array int', '[7]', true, true],
    ['list float', '[7.0]', false, false],
    ['array float', '[7.0]', true, false],
  ]) {
    const prefix = box + alias + `my a:${kind}=${value}\n`;
    const output = matching && (!requiredArray || isArray) ? '[7]\n' : null;
    for (const [boundary, body] of [
      ['parameter', `our f(x:${annotation})=x.v\nsay:f(box {v:a})`],
      ['binding', `my b:${annotation}=box {v:a}\nsay b.v`],
      ['ascription', `my b=box {v:a} as ${annotation}\nsay b.v`],
      ['result', `our f():${annotation}=box {v:a}\nsay f().v`],
    ]) {
      cases.push([alias.trim() + annotation + ' / ' + kind + ' / ' + boundary, prefix + body, output]);
    }
  }
}
for (const outer of ['list', 'array']) for (const inner of ['list', 'array']) {
  const annotation = `box (${outer} (${inner} int))`;
  for (const suppliedOuter of ['list', 'array']) for (const suppliedInner of ['list', 'array']) {
    const kind = `${suppliedOuter} (${suppliedInner} int)`;
    const prefix = box + `my a:${kind}=[[7]]\n`;
    const output = (outer === 'list' || suppliedOuter === 'array') && inner === suppliedInner
      ? '[[7]]\n' : null;
    for (const [boundary, body] of [
      ['parameter', `our f(x:${annotation})=x.v\nsay:f(box {v:a})`],
      ['binding', `my b:${annotation}=box {v:a}\nsay b.v`],
      ['ascription', `my b=box {v:a} as ${annotation}\nsay b.v`],
      ['result', `our f():${annotation}=box {v:a}\nsay f().v`],
    ]) {
      const type = `${outer} (${inner} int)`;
      // Each boundary uses the same diagnostic path as the corresponding
      // plain nested sequence. Return annotations are checked separately
      // from the stored scheme constraints of calls, bindings and ascriptions.
      const expected = output === null ? {
        cause: boundary === 'result' ? 'InconsistentTypes' : 'Branch(Inconsistent)',
        site: boundary === 'parameter' ? 'say:f(box {v:a})'
          : boundary === 'ascription' ? `box {v:a} as ${annotation}` : 'box {v:a}',
      } : boundary === 'parameter' ? { types: [['f', `${annotation} -> ${type}`]] }
        : boundary === 'result' ? { types: [['f', `() -> ${annotation}`]] } : {};
      cases.push([`${annotation} / ${kind} / ${boundary}`, prefix + body, output, expected]);
    }
  }
}
const nestedHide = box +
  'our hide(x:box (array (array int))):box (list (array int))=x\n' +
  'our demand(x:array int)=x[0]\nour demand_outer(x:array (array int))=x[0][0]\n' +
  'my a:array (array int)=[[7]]\nmy b=hide(box {v:a})\n';
cases.push(
  ['inner array and original outer array remain available',
    nestedHide + 'say:(demand(b.v[0]),demand_outer(a))', '(7, 7)\n'],
  ['nested returned list cannot become array', nestedHide + 'say:demand_outer(b.v)', null, { cause: 'Branch(Inconsistent)', site: 'say:demand_outer(b.v)' }],
  ['nested wrong scalar', box + 'our f(x:box (list (array int)))=x.v\nmy a:list (array float)=[[7.0]]\nsay:f(box {v:a})', null, { cause: 'Branch(Inconsistent)', site: 'say:f(box {v:a})' }],
  ['nested monomorphic alias', box + 'type items=list (array int)\nour f(x:box items)=x.v\nmy a:array (array int)=[[7]]\nsay:f(box {v:a})', '[[7]]\n', { types: [['f', 'box (list (array int)) -> list (array int)']] }],
);
const hide = box + 'our hide(x:box (array int)):box (list int)=x\n' +
  'our demand(x:array int)=x[0]\nmy a:array int=[7]\nmy b=hide(box {v:a})\n';
cases.push(
  ['original array remains available', hide + 'say: (b.v,demand(a))', '([7], 7)\n'],
  ['returned list view cannot become array', hide + 'say: demand(b.v)', null],
  ['empty sequence', box + 'our f(x:box (list int))=x.v\nsay:f(box {v:[]})', '[]\n'],
  ['wrong nominal', box + "struct other 'a {v:'a}\nour f(x:box (list int))=x.v\nsay:f(other {v:[7]})", null],
  ['wrong field shape', box + 'our f(x:box (list int))=x.v\nsay:f(box {v:7})', null],
  ['wrong element', box + 'our f(x:box (list int))=x.v\nsay:f(box {v:["bad"]})', null],
);

let Playground;
if (mode === 'playground') {
  const wasm = resolve(path, 'web/playground/src/wasm');
  const api = await import(pathToFileURL(wasm + '/yu_playground.js'));
  api.initSync({module:readFileSync(wasm + '/yu_playground_bg.wasm')});
  Playground = api.Playground;
}
function fresh(source) {
  const p = new Playground();
  try { return JSON.parse(p.run(source)); } finally { p.free(); }
}

let failed = 0;
for (const [label, source, output, expected = {}] of cases) {
  try {
    if (mode === 'cli') {
      for (const args of [['check', '--types-full'], ['run', '--print-roots']]) {
        const r = spawnSync(resolve(path), [...args, '-'], {
          input:source, encoding:'utf8', env:{...process.env, YULANG_CACHE:'off'}, timeout:30000,
        });
        if (r.error) throw r.error;
        assert.equal(r.status, output === null ? 1 : 0, r.stderr);
        if (output === null) {
          if (expected.cause) {
            const start = source.lastIndexOf(expected.site);
            assert.ok(start >= 0, label);
            assert.equal(r.stderr.split('\n')[0], `<stdin>.yu:${start}..${start + expected.site.length}: ${expected.cause}`);
          } else assert.match(r.stderr, args[0] === 'check' ? /InconsistentTypes/ : /InconsistentTypes|compile error/);
          assert.doesNotMatch(r.stderr, /Unsupported\(|Unknown\(/);
          assert.equal(r.stdout, '');
        } else if (args[0] === 'check') {
          assert.equal(r.stderr, '');
          assert.ok(!r.stdout.includes('…'), r.stdout);
          if (expected.types) assert.equal(r.stdout, expected.types.map(([name, type]) => `${name}: ${type}\n`).join(''));
        } else {
          assert.equal(r.stderr, '');
          assert.equal(r.stdout, output + 'run roots [()]\n');
        }
      }
    } else {
      const r = fresh(source);
      if (output === null) {
        assert.equal(r.error?.message, expected.cause ?? 'InconsistentTypes');
        if (expected.site) {
          const start = source.lastIndexOf(expected.site);
          assert.ok(start >= 0, label);
          assert.equal(r.error.start, start);
          assert.equal(r.error.end, start + expected.site.length);
        }
        assert.equal(r.stdout, '');
        assert.deepEqual(r.roots, []);
      } else {
        assert.equal(r.error, null, JSON.stringify(r.error));
        assert.equal(r.stdout, output);
        if (expected.types) assert.deepEqual(r.types, expected.types);
      }
    }
  } catch (e) {
    console.error(label + ': ' + e.message);
    ++failed;
  }
}
if (Playground && !failed) for (const [alias, annotation] of [
  ['', 'box (array int)'],
  ['type items=array int\n', 'box items'],
]) {
  const source = '// 型 🦋\n' + box + alias + 'my a:array int=[7]\n' +
    `our f(x:${annotation})=x.v\nsay:f(box {v:a})`;
  const start = source.indexOf('a:array') + 2;
  const at = Buffer.byteLength(source.slice(0, start));
  const p = new Playground();
  try {
    const original = JSON.parse(p.run(source));
    assert.equal(original.error, null);
    assert.equal(original.stdout, '[7]\n');
    const edited = JSON.parse(p.run_edit(at, at + 5, 'list'));
    const changed = source.slice(0, start) + 'list' + source.slice(start + 5);
    assert.equal(edited.error?.message, 'InconsistentTypes');
    assert.deepEqual(edited.error, fresh(changed).error);
    assert.equal(edited.stdout, '');
    const restored = JSON.parse(p.run_edit(at, at + 5, 'array'));
    for (const k of ['error', 'stdout', 'roots', 'types']) assert.deepEqual(restored[k], original[k]);
  } finally { p.free(); }
}
if (failed) process.exitCode = 1;
console.log(`${mode}: ${cases.length - failed}/${cases.length}`);
