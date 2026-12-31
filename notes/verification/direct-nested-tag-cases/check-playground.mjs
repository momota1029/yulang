import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
assert.ok(process.argv[2], 'usage: node check-playground.mjs <checkout>');
const root=resolve(process.argv[2]);
const wasm=resolve(root,'web/playground/src/wasm');
const api=await import(pathToFileURL(wasm+'/yu_playground.js'));
api.initSync({module:readFileSync(wasm+'/yu_playground_bg.wasm')});
const p=new api.Playground();
const src=readFileSync(resolve(root,'crates/yu-core/tests/fixtures/nested-tag-case.yu'),'utf8');
const expected='31\n11\n31\n(1, 2)\n7\n()\n8\n41\n42\n7\n7\n[3, 4]\n5\n()\n9\n';
const parse=s=>JSON.parse(s);
const fresh=s=>{const f=new api.Playground();try{return parse(f.run(s))}finally{f.free()}};
try{
 const initial=parse(p.run(src));assert.equal(initial.error,null,JSON.stringify(initial.error));assert.equal(initial.stdout,expected);assert.deepEqual(initial.types,[['choose','bool -> [out] int']]);
 const part=':outer (:inner false) -> 2\n    _ -> {say 99; 3}', replacement=':outer (:inner false) if true -> 2';
 const at=src.indexOf(part);assert.ok(at>=0);const offset=Buffer.byteLength(src.slice(0,at));
 const bad=parse(p.run_edit(offset,offset+Buffer.byteLength(part),replacement)), full=fresh(src.replace(part,replacement));
 assert.ok(bad.error); assert.equal(bad.stdout,'');assert.deepEqual(bad.error,full.error);
 // A compile error leaves the last successful source intact. Use that
 // range for a valid edit before restoring the successful edit itself.
 const valid=part.replace('-> 2','-> 4');
 const changed=parse(p.run_edit(offset,offset+Buffer.byteLength(part),valid));
 assert.equal(changed.error,null,JSON.stringify(changed.error));
 assert.equal(changed.stdout,expected.replace('(1, 2)','(1, 4)'));
 const restored=parse(p.run_edit(offset,offset+Buffer.byteLength(valid),part));
 for(const key of ['error','types','stdout','roots']) assert.deepEqual(restored[key],initial[key],key);
 const cases=[
 ['missing Boolean','our f(b:bool)=case (:outer (:inner b)): :outer (:inner true) -> 1\nsay: f true','NonExhaustiveCase'],
 ['guarded Unit','say: case (:ok :ready):\n    :ok (:ready) if true -> 1','NonExhaustiveCase'],
 ['dormant binder','our f()=case (:outer (:inner (just 7))): :outer (:inner v) -> v, _ -> {my wrong:int=true;wrong}\nf()','InconsistentTypes'],
 ];
 for(const [name,s,err] of cases){const r=fresh(s);assert.equal(r.error?.message,err,name+': '+JSON.stringify(r));assert.equal(r.stdout,'');}
 const any=fresh('our pass(x:any)=case (:outer (:inner x)): :outer (:inner v) -> v\npass [1,2]\npass ()\npass [(1,true)]');
 assert.equal(any.error,null,JSON.stringify(any.error));assert.deepEqual(any.types,[['pass','any -> any']]);assert.deepEqual(any.roots,['[1, 2]','()','[(1, true)]']);
 console.log('nested structural tags: fixture, invalid coverage, restored edit, dormant body, any roots pass');
}finally{p.free()}
