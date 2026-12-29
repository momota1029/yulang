import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
const root=process.argv[2];
const {initSync,Playground}=await import(pathToFileURL(root+'/web/playground/src/wasm/yu_playground.js'));
initSync({module:readFileSync(root+'/web/playground/src/wasm/yu_playground_bg.wasm')});
for(const body of [
  'our p()=(1 as int)\nsay 3',
  'our p()={my unused=(1 as ((int)));2}\nsay 3',
  'our p=\\()->(1 as int)\nsay 3',
  'mod child:\n    our p()=(1 as int)\nsay 3',
  'our p()=([] as list int)\nsay 3',
  'our p()=([] as list (list int))\nsay 3',
  'our p()=([] as array int)\nsay 3',
  'our p()=(1, 2) as (int, int)\nsay 3',
  'our p()=({x:1,y:2,} as {x:int,y:int})\nsay 3',
  'our p()=((1, 2), 3) as ((int, int), int)\nsay 3',
  'our p()=[] as list (int, int)\nsay 3',
  'our p()=({x:1,y:[2],} as {x:int,y:list int})\nsay 3',
  'our p()=({x:1,} as {x?:int,x:int})\nsay 3',
]){
  const source='// 型 🦋\n'+body, idx=source.lastIndexOf('int'), start=Buffer.byteLength(source.slice(0,idx));
  const p=new Playground(), initial=JSON.parse(p.run(source));
  assert.equal(initial.error,null,source);assert.equal(initial.stdout,'3\n');
  const altered=source.slice(0,idx)+'missing_type'+source.slice(idx+3);
  const fresh=JSON.parse(new Playground().run(altered)), edited=JSON.parse(p.run_edit(start,start+3,'missing_type'));
  assert.deepEqual(edited.error,fresh.error,altered);
  assert.equal(edited.error.message,'Unknown("missing_type")',altered);
  assert.equal(edited.error.start,start);assert.equal(edited.error.end,start+12);
  assert.equal(edited.stdout,'');assert.deepEqual(edited.roots,[]);
  // Failed compilation leaves the last successfully compiled source unchanged.
  const restored=JSON.parse(p.run_edit(start,start+3,'int'));
  assert.equal(restored.error,null,source);
  for(const k of ['stdout','roots','types'])assert.deepEqual(restored[k],initial[k],source);
}
for(const [body,original,replacement] of [
  ['our p()=(1 as int)\nsay 3','int','int int'],
  ['our p()=([] as list int)\nsay 3','list int','list int bool'],
  ['our p()=([] as list int)\nsay 3','list int','list'],
]){
  const source='// 型 🦋\n'+body, idx=source.lastIndexOf(original), start=Buffer.byteLength(source.slice(0,idx));
  const p=new Playground(), initial=JSON.parse(p.run(source));
  assert.equal(initial.error,null,source);assert.equal(initial.stdout,'3\n');
  const altered=source.slice(0,idx)+replacement+source.slice(idx+original.length);
  const edited=JSON.parse(p.run_edit(start,start+Buffer.byteLength(original),replacement));
  const fresh=JSON.parse(new Playground().run(altered));
  assert.deepEqual(edited.error,fresh.error,altered);
  assert.equal(edited.error.message,'Arity',altered);
  assert.equal(Buffer.from(altered).subarray(edited.error.start,edited.error.end).toString().trim(),replacement);
  assert.equal(edited.stdout,'');assert.deepEqual(edited.roots,[]);
  const restored=JSON.parse(p.run_edit(start,start+Buffer.byteLength(original),original));
  assert.equal(restored.error,null,source);
  for(const k of ['stdout','roots','types'])assert.deepEqual(restored[k],initial[k],source);
}
for(const body of [
  "type seq 'a=list 'a\nour p()=([] as seq int)\nsay 3",
  "type seq 'a=list 'a\nour f(x:seq int)=7\nsay 3",
  "type seq 'a=list 'a\nour f(x:list (seq int))=7\nsay 3",
  "struct box 'a {v:'a}\nour p(x)=x as box int\nsay 3",
  "our f(x:vec float)=x\nsay 3",
  "our f(x:mat float)=x\nsay 3",
  "our p(x)=x as vec float\nsay 3",
  "our p(x)=x as mat float\nsay 3",
]){
  const original=body.includes('vec float')?'vec':body.includes('mat float')?'mat':body.includes('struct')?'box':'seq';
  const replacement='missing_type', source='// 型 🦋\n'+body;
  const element=['vec','mat'].includes(original)?'float':'int';
  const idx=source.lastIndexOf(original+' '+element), start=Buffer.byteLength(source.slice(0,idx));
  const p=new Playground(), initial=JSON.parse(p.run(source));
  assert.equal(initial.error,null,source);assert.equal(initial.stdout,'3\n');
  const altered=source.slice(0,idx)+replacement+source.slice(idx+original.length);
  const fresh=JSON.parse(new Playground().run(altered)), edited=JSON.parse(p.run_edit(start,start+original.length,replacement));
  assert.deepEqual(edited.error,fresh.error,altered);
  assert.equal(edited.error.message,'Unknown("missing_type")',altered);
  assert.equal(edited.error.start,start);assert.equal(edited.error.end,start+replacement.length);
  assert.equal(edited.stdout,'');assert.deepEqual(edited.roots,[]);
  const restored=JSON.parse(p.run_edit(start,start+original.length,original));
  assert.equal(restored.error,null,source);
  for(const k of ['stdout','roots','types'])assert.deepEqual(restored[k],initial[k],source);
}
for(const [body,original,replacement,spelling] of [
  ['mod owner:\n    pub type scalar=int\nour p(x)=x as (int,owner::scalar)\nsay 3','owner::scalar','absent::scalar','absent::scalar'],
  ['mod owner:\n    pub type scalar=int\nour p(x)=x as {a:owner::scalar}\nsay 3','owner::scalar','absent::scalar','absent::scalar'],
  ['mod owner:\n    pub type scalar=int\nour p(x)=x as {a?:int,a:owner::scalar}\nsay 3','owner::scalar','absent::scalar','absent::scalar'],
  ['mod owner:\n    pub type scalar=int\nour p(x)=x as list (int,owner::scalar)\nsay 3','owner::scalar','absent::scalar','absent::scalar'],
  ["mod owner:\n    pub struct box 'a {v:'a}\nour p(x)=x as owner::box int\nsay 3",'owner::box int','absent::box int','absent::box int'],
  ['our p(x)=x as std::control::var::ref _ int\nsay 3','::ref _ int','::absent _ int','::absent'],
  ['our p()=[] as std::data::list::list int\nsay 3','::list int','::absent int','::absent'],
]){
  const source='// 型 🦋\n'+body, idx=source.lastIndexOf(original), start=Buffer.byteLength(source.slice(0,idx));
  const p=new Playground(), initial=JSON.parse(p.run(source));
  assert.equal(initial.error,null,source);assert.equal(initial.stdout,'3\n');
  const altered=source.slice(0,idx)+replacement+source.slice(idx+original.length);
  const fresh=JSON.parse(new Playground().run(altered)), edited=JSON.parse(p.run_edit(start,start+Buffer.byteLength(original),replacement));
  assert.deepEqual(edited.error,fresh.error,altered);
  assert.equal(edited.error.message,'Unknown("absent")',altered);
  assert.equal(Buffer.from(altered).subarray(edited.error.start,edited.error.end).toString().trim(),spelling);
  assert.equal(edited.stdout,'');assert.deepEqual(edited.roots,[]);
  // A failed edit keeps the last successfully compiled source.
  const restored=JSON.parse(p.run_edit(start,start+Buffer.byteLength(original),original));
  assert.equal(restored.error,null,source);
  for(const k of ['stdout','roots','types'])assert.deepEqual(restored[k],initial[k],source);
}
console.log('PASS ordinary inline annotation names and arities, UTF-8 fresh/edit/restore');
