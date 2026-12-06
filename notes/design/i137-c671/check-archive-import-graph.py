import concurrent.futures,json,os,subprocess as sp,sys
from pathlib import Path
root,objects,lean=map(lambda arg:Path(arg).resolve(),sys.argv[1:4])
graph=json.loads((root/'deps.json').read_text())
source=root/'lean'
std=lean.parent.parent/'lib'/'lean'
env=dict(os.environ,LEAN_PATH=str(objects))
def check(entry):
 mod,ds=entry
 path=source/(mod.replace('.','/')+'.lean')
 proc=sp.run([str(lean),'--deps',str(path)],env=env,check=True,capture_output=True,text=True,timeout=20)
 core=set();local=set()
 for name in proc.stdout.splitlines():
  p=Path(name)
  if p.is_relative_to(objects):dest=local;rel=p.relative_to(objects)
  elif p.is_relative_to(std):dest=core;rel=p.relative_to(std)
  else:raise ValueError((mod,p))
  if rel.suffix!='.olean':raise ValueError((mod,p))
  dest.add(str(rel.with_suffix('')).replace('/','.'))
 expectedLocal={a for a in ds if a in graph}
 expectedCore=set(ds)-expectedLocal
 assert local==expectedLocal,(mod,local,expectedLocal)
 assert core-{'Init'}==expectedCore-{'Init'},(mod,core,expectedCore)
 return mod
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as e:
 for i,m in enumerate(e.map(check,graph.items()),1):
  if i%500==0:print('Lean import graph agreement:',i,flush=True)
print('Lean --deps independently agreed on every archived import:',len(graph))
