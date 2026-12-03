#!/usr/bin/env python3
"""Compare sorted fixture-order projections of separate Rust and Lean runs."""
from pathlib import Path
from hashlib import sha256
import sys
root=Path(sys.argv[1])
r=(root/'rust-tape.tsv').read_bytes().splitlines(keepends=True)
l=(root/'lean-tape.tsv').read_bytes().splitlines(keepends=True)
rr=(root/'rust-raw.log').read_bytes().splitlines(keepends=True)
ll=(root/'lean-raw.log').read_bytes().splitlines(keepends=True)
def check(lhs,rhs,tag):
    left=b''.join(x for x in lhs if x.startswith(tag+b'\t'))
    right=b''.join(x for x in rhs if x.startswith(tag+b'\t'))
    assert left==right,tag
    print(tag.decode(),left.count(b'\n'),sha256(left).hexdigest(),sep='\t')
    return left
rows=check(r,l,b'ROW')
check(r,l,b'PART')
check(rr,ll,b'RAW')
files=sorted((root/'fixtures').glob('*.yu'))
positive=[s for s in rr if b'zero recovery/diagnostics and lossless' in s]
assert len(positive)==len(files)==81
print('FILES',len(files),sum(len(f.read_bytes()) for f in files),sep='\t')
combined=b''.join(f.name.encode()+b'\0'+f.read_bytes() for f in files)
print('TEXT-SHA256',sha256(combined).hexdigest(),sep='\t')
atoms=sum(len(s.strip(b'\n').split(b'\t')[-1].split(b',')) for s in rows.splitlines())
print('ATOMS',atoms,sep='\t')
