import hashlib,sys
from pathlib import Path
archive,plan,build,cacheCheck=map(Path,sys.argv[1:5])
ledger=build/'source-object.tsv'
expected={p.removeprefix('lean/').removesuffix('.lean').replace('/','.'):sha
    for sha,p in map(str.split,(archive/'closure.sha').read_text().splitlines())}
freshDigest={s:(t,b) for s,t,b in (line.split('\t') for line in cacheCheck.read_text().splitlines())}
rows=sorted(line.split('\t') for line in ledger.read_text().splitlines())
seen=set();stat={'cached strict':0,'strict direct':0}
import json
cache=json.loads((plan/'cache.json').read_text())
for srcHash,m,mode,inHash,outHash in rows:
 assert m not in seen and expected[m]==srcHash,(m,srcHash)
 seen.add(m);stat[mode]+=1
 p=m.replace('.','/')
 body=(archive/'lean'/(p+'.lean')).read_bytes()
 assert hashlib.sha1(b'blob '+str(len(body)).encode()+b'\0'+body).hexdigest()==srcHash,m
 o=(build/'objects'/(p+'.olean'))
 assert o.is_file(),m
 if mode=='cached strict':
  trace=cache[m]
  assert o.is_symlink() and o.resolve()==Path(trace['obj']).resolve()
  assert freshDigest[trace['src']]==(inHash,outHash)==(trace['text'],trace['bin'])
 else:
  assert not o.is_symlink() and hashlib.sha256(o.read_bytes()).hexdigest()==outHash,m
assert len(seen)==len(expected)==4708
assert stat=={'cached strict':3881,'strict direct':827},stat
for m in ['Yulang.GeneralDeclarativeI65I74SurfaceA2I136Goal651',
          'Yulang.GeneralDeclarativeI65I74SurfaceA2I131Pilot648']:
 row=next(r for r in rows if r[1]==m)
 print(f'READBACK {m} {row[0]} {row[2]} {row[-1]}')
print('PASS original archive object ledger: 4708 exact sources; 3881 rehashed matching trace objects and 827 fresh strict objects')
