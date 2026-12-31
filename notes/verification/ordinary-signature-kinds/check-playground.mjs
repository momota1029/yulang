import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';

const root=process.argv[2];
const {initSync, Playground}=await import(pathToFileURL(root+'/web/playground/src/wasm/yu_playground.js'));
initSync({module:readFileSync(root+'/web/playground/src/wasm/yu_playground_bg.wasm')});
for(const [body,earlier,later] of [
  ["struct pack 'p {v:list 'p}\nour hold(x:pack 'a,f:()->['e] int)=7",'Type','Row'],
  ["struct box 'b {v:'b}\nstruct rowbox 'r {f:()->['r] int}\nour hold(x:box (rowbox 'e),v:'a)=7",'Row','Type'],
  ["struct outer 'p {v:rowbox 'p}\nstruct rowbox 'r {f:()->['r] int}\nour hold(v:'a,x:outer 'e)=7",'Type','Row'],
  ["struct spare 'h 'b {v:'b}\nour hold(x:spare 'a int,f:()->['e] int)=7",'Type','Row'],
  ["struct spare 'h 'b {v:'b}\nour hold(f:()->['e] int,x:spare (('a)) int)=7",'Row','Type'],
  ["our f(x:'a,y:()->['e] int)=7",'Type','Row'],
  ["our f(y:()->['e] int,x:'a)=7",'Row','Type'],
  ["our f()={my g(x:'a,y:()->['e] int)=7;2}",'Type','Row'],
  ["our f=\\(x:'a,y:()->['e] int)->7",'Type','Row'],
  ["our f(r:ref 'e int,v:'a)=3",'Row','Type'],
  ["our f(v:'a,r:std::prelude::ref 'e int)=3",'Type','Row'],
  ["our f(r:ref _ 'a,v:()->['e] int)=3",'Type','Row'],
]){
  const source='// 型を編集 🦋\n'+body+'\nsay 3', at=Buffer.byteLength(source.slice(0,source.indexOf("'a")));
  const p=new Playground(), initial=JSON.parse(p.run(source));
  assert.equal(initial.error,null); assert.equal(initial.stdout,'3\n');
  const changed=source.replace("'a","'e"), first=Buffer.byteLength(changed.slice(0,changed.indexOf("'e")));
  const second=Buffer.byteLength(changed.slice(0,changed.lastIndexOf("'e")));
  const edited=JSON.parse(p.run_edit(at,at+2,"'e"));
  const fresh=JSON.parse(new Playground().run(changed));
  assert.deepEqual(edited.error,fresh.error);
  assert.equal(edited.error.message,`InconsistentKinds { expected: "${later}", actual: "${earlier}", first: ${first}..${first+2} }`);
  assert.equal(edited.error.start,second); assert.equal(edited.error.end,second+2);
  assert.equal(edited.stdout,''); assert.deepEqual(edited.roots,[]);
  const restored=JSON.parse(p.run_edit(at,at+2,"'a"));
  assert.equal(restored.error,null); assert.equal(restored.stdout,initial.stdout);
  assert.deepEqual(restored.types,initial.types);
}
console.log('PASS UTF-8 written-kind diagnostics on fresh and edited Playground sources');
