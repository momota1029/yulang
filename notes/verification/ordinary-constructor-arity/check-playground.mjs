import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
const root=process.argv[2];
const {initSync, Playground}=await import(pathToFileURL(root+'/web/playground/src/wasm/yu_playground.js'));
initSync({module:readFileSync(root+'/web/playground/src/wasm/yu_playground_bg.wasm')});
for(const [body,from,to] of [
  ['our f(x:int)=7','int','int int'],
  ['our f(x:list int)=7','list int','list'],
  ['our f=\\(x:bool)->7','bool','bool int'],
  ['struct holder {v:float}','float','float int'],
]){
  const prefix='// 型を編集 🦋\n', s=prefix+body+'\nsay 3', at=Buffer.byteLength(s.slice(0,s.indexOf(from))), p=new Playground();
  const init=JSON.parse(p.run(s));assert.equal(init.error,null);assert.equal(init.stdout,'3\n');
  const altered=s.replace(from,to), edit=JSON.parse(p.run_edit(at,at+from.length,to)), fresh=JSON.parse(new Playground().run(altered));
  assert.deepEqual(edit.error,fresh.error);assert.ok(edit.error,s);assert.equal(edit.error.message,'Arity');
  assert.equal(edit.error.start,at);assert.equal(edit.error.end,at+to.length);assert.equal(edit.stdout,'');assert.deepEqual(edit.roots,[]);
  const checked=JSON.parse(p.run_edit(at,at+from.length,from));assert.equal(checked.error,null);assert.equal(checked.stdout,init.stdout);assert.deepEqual(checked.types,init.types);
}
console.log('PASS four UTF-8 kind diagnostics, fresh and edited, with no output and clean rollback');
