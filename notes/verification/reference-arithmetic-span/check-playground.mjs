import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';

const root=process.argv[2];
const {initSync,Playground}=await import(pathToFileURL(root+'/web/playground/src/wasm/yu_playground.js'));
initSync({module:readFileSync(root+'/web/playground/src/wasm/yu_playground_bg.wasm')});
for (const [body,from,to,argument] of [
  ['my $n=0\n$n.add 1','$n','&n','1'],
  ['my $n=0\n1.add $n','$n','&n','&n'],
  ['my $n=0\n($n).add(1)','$n','&n','(1)'],
  ['my $n=0\n$n.add: 1','$n','&n',': 1'],
  ['my $n=0\n&n.get()','get','add','()'],
]){
  const source='// 診断の位置 🦋\n'+body, index=source.lastIndexOf(from);
  const at=Buffer.byteLength(source.slice(0,index)), changed=source.slice(0,index)+to+source.slice(index+from.length);
  const p=new Playground(), initial=JSON.parse(p.run(source));
  assert.equal(initial.error,null,source);
  const editing=JSON.parse(p.run_edit(at,at+Buffer.byteLength(from),to));
  const fresh=JSON.parse(new Playground().run(changed));
  assert.deepEqual(editing.error,fresh.error,changed);
  assert.equal(editing.error.message,'InconsistentTypes');
  const start=Buffer.byteLength(changed.slice(0,changed.lastIndexOf(argument)));
  assert.equal(editing.error.start,start,changed);
  assert.equal(editing.error.end,start+Buffer.byteLength(argument),changed);
  const restored=JSON.parse(p.run_edit(at,at+Buffer.byteLength(from),from));
  assert.equal(restored.error,null,source);
  assert.deepEqual(restored.roots,initial.roots);
  assert.deepEqual(restored.types,initial.types);
}
console.log('PASS five fresh and edited reference arithmetic diagnostic ranges');
