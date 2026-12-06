import json,os,sys
from pathlib import Path
src=Path(sys.argv[1]).resolve()
old=Path(sys.argv[2]).resolve()
out=Path(sys.argv[3]).resolve()
out.mkdir(parents=True,exist_ok=True)
graph=json.loads((src/'deps.json').read_text())
assert len(graph)==len((src/'closure.sha').read_text().splitlines())
pairs={}
for mod in graph:
 stem=mod.replace('.','/')
 s=(old/(stem+'.lean'))
 o=(old/('.lake/build/lib/lean/'+stem+'.olean'))
 p=(src/('lean/'+stem+'.lean'))
 t=o.with_suffix('.trace')
 if s.is_file() and o.is_file() and t.is_file() and p.read_bytes()==s.read_bytes():
  rec=json.loads(t.read_text())
  if (rec.get('synthetic') is False and rec.get('schemaVersion')=='2025-09-10'
      and all(e.get('level')=='trace' for e in rec.get('log',[]))):
   inputs=dict(rec['inputs'])
   expects=rec.get('outputs',{}).get('o')
   commit=[v for k,v in inputs.items() if k=='Lean 4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc']
   if expects and len(expects)==1 and commit and 'Module.leanArgs: #[--trust=0]' in inputs and str(s) in inputs:
    pairs[mod]={'src':str(s),'obj':str(o),'text':inputs[str(s)],'bin':expects[0].removesuffix('.olean')}
(out/'cache.json').write_text(json.dumps(pairs,indent=2)+"\n")
(out/'cache.tsv').write_text(''.join(f"{d['src']}\t{d['obj']}\n" for d in pairs.values()))
print(len(graph),len(pairs))
