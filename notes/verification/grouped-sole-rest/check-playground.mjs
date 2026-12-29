import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';

const root=process.argv[2];
const {initSync,Playground}=await import(pathToFileURL(root+'/web/playground/src/wasm/yu_playground.js'));
initSync({module:readFileSync(root+'/web/playground/src/wasm/yu_playground_bg.wasm')});
for(const [body,name,group] of [
  ['our f ([..xs]:list int)=xs\nsay: f []\nsay: f [1,2]','xs','(xs)'],
  ['my f = \\([..xs])->xs\nsay: f [3,4]','xs','((xs))'],
  ['my [..xs]={say 19; [5,6]}\nsay: xs','xs','(xs)'],
  ['our f ([.._])=7\nsay: f {say 19; []}','_','(_)'],
]){
  const source='// 型 🦋\n'+body;
  const index=source.indexOf('..'+name)+2;
  const at=Buffer.byteLength(source.slice(0,index));
  const p=new Playground(),initial=JSON.parse(p.run(source));
  assert.equal(initial.error,null,source);
  const changed=source.slice(0,index)+group+source.slice(index+name.length);
  const edited=JSON.parse(p.run_edit(at,at+Buffer.byteLength(name),group));
  const fresh=JSON.parse(new Playground().run(changed));
  for(const current of [edited,fresh]){
    assert.equal(current.error,null,changed);
    for(const key of ['stdout','roots','types']) assert.deepEqual(current[key],initial[key],changed);
  }
  const restored=JSON.parse(p.run_edit(at,at+Buffer.byteLength(group),name));
  assert.equal(restored.error,null,source);
  for(const key of ['stdout','roots','types']) assert.deepEqual(restored[key],initial[key],source);
}
console.log('PASS four grouped sole-rest fresh/edit/restore observations');
