import sys,json,subprocess as sp,os,hashlib,time,concurrent.futures
from pathlib import Path
root,plan,out,lean=map(lambda x:Path(x).resolve(),sys.argv[1:5])
workers=int(sys.argv[5])
assert 1<=workers<=8
src=root/'lean'; out.mkdir(parents=True,exist_ok=True)
obj=out/'objects';log=out/'logs'
obj.mkdir(exist_ok=True);log.mkdir(exist_ok=True)
graph=json.loads((root/'deps.json').read_text())
order=[(n[len('lean/'):-len('.lean')].replace('/','.'),h) for h,n in
       map(str.split,(root/'closure.sha').read_text().splitlines())]
refs={m:h for m,h in order}
assert len(refs)==len(graph)==len(order)
mapkey=lambda m: m.replace('.','/')
pmod=lambda m:src/(mapkey(m)+'.lean')
omod=lambda m:obj/(mapkey(m)+'.olean')
def gitHash(path):
 data=path.read_bytes()
 return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
cached=json.loads((plan/'cache.json').read_text())
hashes={s:(h,o) for s,h,o in map(lambda x:x.split('\t'),(plan/'hash-result.tsv').read_text().splitlines())}
assert len(hashes)==len(cached)
stable=set(); fresh=set(); waiting={}
start=time.monotonic()
observations=open(out/'source-object.tsv','w')
for m,h in order:
 s=pmod(m); dst=omod(m)
 assert gitHash(s)==h,(m,h)
 deps=[d for d in graph[m] if d in refs]
 assert all(d in stable or d in fresh for d in deps),(m,deps)
 trace=cached.get(m)
 if trace and hashes.get(trace['src'])==(trace['text'],trace['bin']) and all(d in stable for d in deps):
  old=Path(trace['obj']);assert not dst.exists(),dst
  if any(old.with_suffix(ext).exists() for ext in ('.olean.private','.olean.server')):
   raise ValueError(f'cannot assume auxiliary object trace for {m}')
  dst.parent.mkdir(parents=True,exist_ok=True)
  dst.symlink_to(old)
  stable.add(m)
  observations.write(f"{h}\t{m}\tcached strict\t{trace['text']}\t{trace['bin']}\n")
 else:
  fresh.add(m);waiting[m]=set(deps)&fresh
observations.flush()
print("Preflight",len(order),"exact sources;",len(stable),"selected cached strict objects;",len(fresh),"rebuilds",flush=True)
env=dict(os.environ,LEAN_PATH=str(obj))
env.pop('LEAN_SYSROOT',None)
reverse={}
for m,ds in waiting.items():
 for d in ds:reverse.setdefault(d,[]).append(m)
ready=[m for m,_ in order if m in waiting and not waiting[m]]
def compile(m):
 o=omod(m);o.parent.mkdir(parents=True,exist_ok=True)
 f=log/(mapkey(m).replace('/','-')+'.log')
 with f.open('wb') as err:
  completed=sp.run([str(lean),'-j','1','--trust=0','-DwarningAsError=true',f'--root={src}',
                   '-o',str(o),str(pmod(m))],stdout=err,stderr=sp.STDOUT,cwd=src,env=env,timeout=420)
 if completed.returncode or not o.is_file():
  raise ValueError(f"{m} exit {completed.returncode}\n{f.read_text()[-6000:]}")
 return hashlib.sha256(o.read_bytes()).hexdigest()
done=0
with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
 active={}
 while active or ready:
  while ready and len(active)<workers:
   m=ready.pop(0);active[ex.submit(compile,m)]=m
  for fut in concurrent.futures.wait(active,return_when=concurrent.futures.FIRST_COMPLETED).done:
   m=active.pop(fut);d=fut.result();done+=1
   observations.write(f"{refs[m]}\t{m}\tstrict direct\t-\t{d}\n")
   observations.flush()
   if done%25==0 or done==len(fresh):print(f"rebuilds {done}/{len(fresh)}, elapsed {time.monotonic()-start:.1f}s",flush=True)
   for n in reverse.get(m,[]):
    waiting[n].remove(m)
    if not waiting[n]:ready.append(n)
assert done==len(fresh),(done,len(fresh))
print("C651 exact closure compiled under Lean 4.35.0 using validated source-identical cached modules and strict new objects",flush=True)
