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
  ["mod owner:\n    struct box 'a {v:'a}\nour p(x)=x as owner::box int\nsay 3",'owner::box int','absent::box int','absent::box int'],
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
for(const [body,name,spelling] of [
  [
    "our p(x)=x as std::text::regex::captures int",
    "captures",
    "::captures"
  ],
  [
    "our p(x)=x as std::text::regex::absent int",
    "absent",
    "::absent"
  ],
  [
    "our p(x:std::text::regex::captures int)=x",
    "captures",
    "::captures"
  ],
  [
    "our p(x)=x as (int,std::text::regex::captures)",
    "captures",
    "::captures"
  ],
  [
    "our p(x)=x as std::text::path::of_bytes int",
    "of_bytes",
    "::of_bytes"
  ],
  [
    "our p(x)=x as std::text::path::absent int",
    "absent",
    "::absent"
  ],
  [
    "our p()=if true: 1 else: std::text::regex::not_exported()",
    "not_exported",
    "::not_exported"
  ],
  [
    "our p()=std::text::path::not_exported()",
    "not_exported",
    "::not_exported"
  ]
]){
  const source='// 型 🦋\n'+body+'\nsay 3';
  const p=new Playground();
  try{
    const r=JSON.parse(p.run(source));
    assert.equal(r.error?.message,`Unknown("${name}")`,source);
    assert.equal(Buffer.from(source).subarray(r.error.start,r.error.end).toString(),spelling,source);
    assert.equal(r.stdout,'');assert.deepEqual(r.roots,[]);
  }finally{p.free();}
}
for(const [body,original,replacement,expected] of [
  ['our p(p:std::text::path::path)=p.show\nmy q=std::text::path::of_bytes (std::text::str::to_bytes "abc")\nsay: p(q)','::path)=','::of_bytes)=','abc\n'],
  ['say: std::text::regex::is_match "a" "abc"','::is_match','::not_exported','ok true\n'],
]){
  const source='// 型 🦋\n'+body, idx=source.indexOf(original), start=Buffer.byteLength(source.slice(0,idx));
  const p=new Playground();
  try{
    const initial=JSON.parse(p.run(source));assert.equal(initial.error,null,source);assert.equal(initial.stdout,expected);
    const changed=source.slice(0,idx)+replacement+source.slice(idx+original.length);
    const fresh=JSON.parse(new Playground().run(changed)),edited=JSON.parse(p.run_edit(start,start+Buffer.byteLength(original),replacement));
    assert.deepEqual(edited.error,fresh.error,changed);
    const name=replacement.slice(2).split(')')[0];
    assert.equal(edited.error.message,`Unknown("${name}")`,changed);
    assert.equal(Buffer.from(changed).subarray(edited.error.start,edited.error.end).toString(),'::'+name);
    assert.equal(edited.stdout,'');assert.deepEqual(edited.roots,[]);
    const restored=JSON.parse(p.run_edit(start,start+Buffer.byteLength(original),original));
    assert.equal(restored.error,null);for(const k of ['stdout','roots','types'])assert.deepEqual(restored[k],initial[k],source);
  }finally{p.free();}
}
for(const [source,stdout] of [
  [
    "mod std:\n    pub mod text:\n        pub mod regex:\n            pub struct captures 'a {v:'a}\nour p(x)=x as std::text::regex::captures int\nsay 3",
    "3\n"
  ],
  [
    "mod std:\n    pub mod text:\n        pub mod path:\n            pub struct of_bytes 'a {v:'a}\nour p(x)=x as std::text::path::of_bytes int\nsay 3",
    "3\n"
  ],
  [
    "mod std:\n    pub mod text:\n        pub mod regex:\n            pub not_exported()=7\nsay: std::text::regex::not_exported()",
    "7\n"
  ]
]){
  const p=new Playground();try{const r=JSON.parse(p.run(source));assert.equal(r.error,null,source);assert.equal(r.stdout,stdout);}finally{p.free();}
}
console.log('PASS ordinary inline annotation names and arities, UTF-8 fresh/edit/restore');

// A bare declaration is band-visible; an explicit my remains private.
{
  const body="mod owner:\n    struct box 'a {v:'a}\nour p(x)=x as owner::box int\nsay 3";
  const p=new Playground(), original=JSON.parse(p.run(body));
  assert.equal(original.error,null);assert.equal(original.stdout,'3\n');
  const privateBody=body.replace('    struct','    my struct');
  const hidden=JSON.parse(new Playground().run(privateBody));
  assert.equal(hidden.error.message,'Unknown("box")');
  assert.equal(Buffer.from(privateBody).subarray(hidden.error.start,hidden.error.end).toString().trim(),'::box');
  assert.equal(hidden.stdout,'');assert.deepEqual(hidden.roots,[]);
  assert.deepEqual(JSON.parse(new Playground().run(body)).types,original.types);
}
