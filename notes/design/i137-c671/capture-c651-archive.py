import argparse,subprocess as sp,re,hashlib,os,sys,json
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument('gitcheckout')
p.add_argument('sha')
p.add_argument('out')
p.add_argument('mods',nargs='+')
p.add_argument('--supplement',type=Path,action='append',default=[])
a=p.parse_args()
os.environ['GIT_NO_LAZY_FETCH']='1'
g=lambda *xs:sp.check_output(['git','-C',a.gitcheckout,*xs],stderr=sp.DEVNULL)
tree={p.split(b'\t')[1].decode():p.split(b'\t')[0].split()[2].decode() for p in g('ls-tree','-rz',a.sha,'lean').split(b'\0') if p}
roots=[*a.supplement,Path(a.gitcheckout)]
missing=[]
hashblob=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
out=Path(a.out)
seen=set()
rows=[]
graph={}
def walk(mod):
 if mod in seen:return
 seen.add(mod)
 if mod.split('.')[0] in {'Lean','Init','Std'}: return
 n='lean/'+mod.replace('.','/')+'.lean'
 sha=tree[n]
 data=next((b for d in roots if (d/n).is_file() for b in [(d/n).read_bytes()] if hashblob(b)==sha),None)
 if data is None:
  try:data=g('cat-file','blob',sha)
  except sp.CalledProcessError:
   missing.append((sha,n));return
 assert hashblob(data)==sha
 graph[mod]=[]
 text=data.decode()
 i=0
 while i<len(text):
  if text[i].isspace():i+=1;continue
  if text.startswith('--',i):
   e=text.find('\n',i);i=e+1 if e>=0 else len(text);continue
  if text.startswith('/-',i):
   depth=1;i+=2
   while depth and i<len(text):
    if text.startswith('/-',i):depth+=1;i+=2
    elif text.startswith('-/',i):depth-=1;i+=2
    else:i+=1
   if depth:raise ValueError(mod)
   continue
  m=re.match(r'(?:public\s+)?(?:meta\s+)?import\s+([A-Za-z0-9_\.]+)',text[i:])
  if m:graph[mod].append(m[1]);walk(m[1]);i+=m.end();continue
  m=re.match(r'(?:prelude|module)\b',text[i:])
  if m:i+=m.end();continue
  break
 rows.append((sha,n))
 target=out/n
 target.parent.mkdir(parents=True,exist_ok=True)
 target.write_bytes(data)
for mod in a.mods:walk(mod)
Path('unavailable.sha').write_text(''.join(f'{s} {n}\n' for s,n in missing))
if missing:print('Missing',len(missing),'visited',len(seen),'resolved',len(rows));sys.exit(2)
(out/'deps.json').write_text(json.dumps(graph,ensure_ascii=False))
(out/'closure.sha').write_text(''.join(f'{s} {n}\n' for s,n in rows))
print(len(rows),'archived modules; standard imports:',sorted(set(seen)-set(graph)))
