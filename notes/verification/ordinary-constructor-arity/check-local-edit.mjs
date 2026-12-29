import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
const root=process.argv[2];
const {initSync,Playground}=await import(pathToFileURL(root+'/web/playground/src/wasm/yu_playground.js'));
initSync({module:readFileSync(root+'/web/playground/src/wasm/yu_playground_bg.wasm')});
for(const [body,from,to] of [
 ['our f()={my plain=42;my g(x:int)=7;plain}','int','int int'],
 ['our f()={my plain=42;my g=\\(x:list int)->7;plain}','list int','list'],
 ['our f()={my plain=42;my z:int=7;plain}','int','int int'],
]){
 const prefix='// 型 🦋\n', inserted='// 前置き 🐈\n', s=prefix+body+'\nsay 3', p=new Playground();
 const init=JSON.parse(p.run(s));assert.equal(init.error,null);assert.equal(init.stdout,'3\n');
 const shifted=inserted+s, shiftedResult=JSON.parse(p.run_edit(0,0,inserted));assert.equal(shiftedResult.error,null);assert.deepEqual(shiftedResult.types,init.types);
 const at=Buffer.byteLength(shifted.slice(0,shifted.indexOf(from))), altered=shifted.replace(from,to), edit=JSON.parse(p.run_edit(at,at+from.length,to)),fresh=JSON.parse(new Playground().run(altered));
 assert.deepEqual(edit.error,fresh.error);assert.ok(edit.error,altered);assert.equal(edit.error.message,'Arity');assert.equal(edit.error.start,at);assert.equal(edit.error.end,at+to.length);assert.equal(edit.stdout,'');assert.deepEqual(edit.roots,[]);
 const checked=JSON.parse(p.run_edit(at,at+from.length,from));assert.equal(checked.error,null);assert.equal(checked.stdout,init.stdout);assert.deepEqual(checked.types,init.types);
}
console.log('PASS 3 nested annotation edits after UTF-8 offset shift, fresh comparison and rollback');
