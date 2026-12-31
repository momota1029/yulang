// Validate the installed declaration, not just the lack of a diagnostic.
import assert from 'node:assert/strict';
import {readFileSync, writeFileSync, mkdtempSync, rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join, resolve} from 'node:path';
import {spawnSync} from 'node:child_process';
import {pathToFileURL} from 'node:url';

const [mode, target] = process.argv.slice(2);
if (!target || !['cli','playground'].includes(mode)) {
  throw Error('usage: node check.mjs cli /path/to/yuami | playground /path/to/checkout');
}
const installed = ['result', 'std::prelude::result', 'std::data::result::result'];
const identity = 'pub keep(x:R int str):R int str=x\n';
const two = identity + 'say: keep (result::ok 7)\nsay: keep (result::err "sad")';
const errors = 'error path_err:\n    missing str\nerror app_err:\n    path from path_err\n';
const variants = [
  {name:'input and return', src:two, out:'ok 7\nerr "sad"\n', cps:true},
  {name:'binding success',src:'my val:R int str=result::ok 7\nsay val',out:'ok 7\n',cps:true},
  {name:'binding error',src:'my val:R int str=result::err "sad"\nsay val',out:'err "sad"\n',cps:true},
  {name:'wrong success slot',src:identity + 'say: keep (result::ok false)',bad:'InconsistentTypes',cps:true},
  {name:'wrong error slot',src:identity + 'say: keep (result::err 7)',bad:'InconsistentTypes',cps:true},
  {name:'dormant return',src:'pub unused():R int str=result::err 9\nsay 3',bad:'InconsistentTypes'},
  {name:'missing slot',src:'pub unused(x:R int)=7\nsay 3',bad:'Arity'},
  {name:'extra slot',src:'pub unused(x:R int str bool)=7\nsay 3',bad:'Arity'},
  {name:'linked function',src:'mod child:\n    pub keep(x:R int str):R int str=x\nsay: child::keep (result::ok 7)',out:'ok 7\n'},
  {name:'transparent alias',src:'type answer = R int str\nmy x:answer=result::err "sad"\nsay x',out:'err "sad"\n'},
  {name:'stored elements',src:'my xs:list (R int str)=[result::ok 7,result::err "sad"]\nsay xs',out:'[ok 7, err "sad"]\n'},
  {name:'wrong stored element',src:'my xs:list (R int str)=[result::ok 7,result::err 3]\nsay xs',bad:'InconsistentTypes'},
  {name:'success of wrap',src:errors+'my x:R int path_err=path_err::wrap: 7\nsay x',out:'ok 7\n'},
  {name:'error of wrap',src:errors+'my x:R int path_err=path_err::wrap: fail (path_err::missing "road")\nsay x',compareOutput:true},
  {name:'wrong family of successful wrap',src:errors+'my x:R int app_err=path_err::wrap: 7\nsay x',bad:'InconsistentTypes'},
  {name:'mismatched kinds',src:"our f(x:R str 'e,y:()->['e] int)=1\nsay 3",bad:'InconsistentKinds'},
];
// Different lexical declarations are deliberately not compared with the bare name.
const extras = [
  {name:'bare shadow',src:'struct result {value:int}\n'+two, paths:installed.slice(1),out:'ok 7\nerr "sad"\n'},
  {name:'local std record',src:"mod std:\n    pub mod prelude:\n        pub struct result 'a 'b {left:'a,right:'b}\npub keep(x:std::prelude::result int str)=x.left\nsay: keep (std::prelude::result {left:17,right:\"s\"})",out:'17\n'},
  {name:'wrong owner',src:"mod std:\n    pub mod prelude:\n        pub struct result 'a 'b {left:'a,right:'b}\npub keep(x:std::prelude::result int str)=x.left\nsay: keep (result::ok 17)",bad:'InconsistentTypes'},
  {name:'absent local descendant',src:'mod std:\n    pub mod prelude:\n        pub other=1\npub keep(x:std::prelude::result int str)=x\nsay: keep (result::ok 7)',bad:'Unknown'},
  {name:'excess path',src:'pub keep(x:std::prelude::result::missing int str)=x\nsay: keep (result::ok 7)',reject:true},
  {name:'function is not a type',src:'pub keep(x:std::data::result::map int str)=x\nsay: keep (result::ok 7)',bad:'Unknown'},
];

let Playground;
const binary = resolve(target);
if (mode === 'playground') {
  const wasm = join(binary,'web/playground/src/wasm');
  const lib = await import(pathToFileURL(join(wasm,'yu_playground.js')));
  lib.initSync({module:readFileSync(join(wasm,'yu_playground_bg.wasm'))});
  Playground = lib.Playground;
}
const check = ['check','--types-full'];
const run = ['run'];
const cps = ['run','--experimental-cps'];
function cli(args, src, path = '-', cwd) {
  const p = spawnSync(binary,[...args,path],{cwd, input:src,encoding:'utf8',timeout:30000});
  assert.ifError(p.error);
  return {code:p.status,out:p.stdout,err:p.stderr};
}
function observe(c, src) {
  const bad = c.bad || c.reject;
  if (mode === 'cli') {
    const results = [];
    for (const args of [check,run,...(c.cps?[cps]:[])]) {
      const r = cli(args,src);
      assert.equal(r.code,bad?1:0,JSON.stringify(r));
      if (bad) {
        assert.equal(r.out,'');
        assert.ok(r.err.length);
        // CLI lowering may add a detailed diagnostic instead of the cause.
        if (args===check && c.bad) assert.ok(r.err.includes(c.bad),r.err);
      } else {
        assert.equal(r.err,'');
        if (args!==check && !c.compareOutput) assert.equal(r.out,c.out);
        results.push(r.out);
      }
    }
    return results;
  }
  const s = new Playground();
  try {
    const r = JSON.parse(s.run(src));
    if (bad) {
      assert.ok(r.error);
      if (c.bad) assert.ok(r.error.message.includes(c.bad),r.error.message);
      assert.equal(r.stdout,''); assert.deepEqual(r.roots,[]);
    } else {
      assert.equal(r.error,null,JSON.stringify(r.error));
      if (!c.compareOutput) assert.equal(r.stdout,c.out);
    }
    return bad?[]:[r.types,r.roots,r.stdout];
  } finally {s.free();}
}
let programs=0;
for (const c of [...variants,...extras]) {
  let expected;
  for (const path of c.paths ?? (variants.includes(c)?installed:['result'])) {
    const src=c.src.replaceAll(/\bR\b/g,path)+'\n';
    try {
      const value=observe(c,src);
      if (expected!==undefined) assert.deepEqual(value,expected);
      expected=value;
      programs++;
    } catch(err) {throw Error(c.name+' ('+path+'):\n'+src+'\n'+String(err),{cause:err});}
  }
}
if (mode==='cli') {
  const folder=mkdtempSync(join(tmpdir(),'yuami-result-'));
  try {
    writeFileSync(join(folder,'main.yu'),'mod child;\nsay: child::keep (result::ok 7)\n');
    const reports=[];
    for (const path of installed) {
      writeFileSync(join(folder,'child.yu'),identity.replaceAll(/\bR\b/g,path));
      const t=cli(check,'','main.yu',folder), r=cli(run,'','main.yu',folder);
      assert.equal(t.code,0,t.err);
      assert.deepEqual(r,{code:0,out:'ok 7\n',err:''});
      reports.push(t.out);
    }
    assert.ok(reports.every(x=>x===reports[0]));
  } finally {rmSync(folder,{recursive:true,force:true});}
} else {
  const p=new Playground();
  try {
    const source=two.replaceAll(/\bR\b/g,installed[2])+'\n';
    const at=Buffer.from(source).indexOf('7');
    const first=JSON.parse(p.run(source));
    const changed=JSON.parse(p.run_edit(at,at+1,'false'));
    assert.ok(changed.error?.message.includes('InconsistentTypes'));
    assert.equal(changed.stdout,''); assert.deepEqual(changed.roots,[]);
    // A rejected edit keeps the last successful source revision.
    const recovered=JSON.parse(p.run_edit(at,at+1,'8'));
    const fresh=new Playground();
    try {
      const expected=JSON.parse(fresh.run(source.replace('7','8')));
      assert.equal(recovered.error,null);
      assert.equal(recovered.stdout,'ok 8\nerr "sad"\n');
      for (const field of ['error','stdout','types','roots']) assert.deepEqual(recovered[field],expected[field]);
    } finally {fresh.free();}
    const restored=JSON.parse(p.run_edit(at,at+1,'7'));
    for (const field of ['error','stdout','types','roots']) assert.deepEqual(restored[field],first[field]);
  } finally {p.free();}
}
console.log('PASS '+programs+' '+mode+' result annotation programs');
