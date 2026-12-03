#!/usr/bin/env python3
"""Encode real Rust CST rows/child ranges and literal original slices for Lean."""
from pathlib import Path
import sys,json
rows,raw=map(Path,sys.argv[1:3])
files={Path(p).name:Path(p).read_bytes() for p in sys.argv[3:]}
def interval(a,b): return {'lo':int(a),'hi':int(b)}
rs={f:{'file':f,'heads':[],'children':[]} for f in files}
bounds={}
for z in raw.read_text().splitlines():
 if z.startswith('RAW\t'):
  _,f,i,s,a,b=z.split('\t')
  assert (f,i,s) not in bounds
  bounds[f,i,s]=interval(a,b)
for line in rows.read_text().splitlines():
 z=line.split('\t')
 f=z[1]
 if z[0]=='ROW':
  _,f,i,kind,a,b,x,y,_=z
  assert (a,b)==(x,y) and int(i)==len(rs[f]['heads'])
  rs[f]['heads'].append({'whereAt':interval(a,b),'text':files[f][int(a):int(b)].decode()})
 elif z[0]=='PART':
  _,f,i,owner,a,b,site,node,parent,c,d,x,y,t=z
  rs[f]['children'].append({'ordinal':int(i),'owner':owner,'ownerLoc':interval(a,b),
       'site':site,'node':node,'parent':parent,'container':interval(c,d),
       'authored':interval(x,y),'text':t,'raw':bounds.pop((f,i,site))})
assert not bounds
assert all(p['heads'] and p['children'] for p in rs.values())
print(json.dumps(list(rs.values()),ensure_ascii=False,separators=(',',':')))
