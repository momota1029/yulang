#!/usr/bin/env python3
"""Compare independent raw-byte frames with actual production CST roots."""
from pathlib import Path
from hashlib import sha256
import sys
rust,lean,diag = [Path(s) for s in sys.argv[1:4]]
inputs = {Path(s).name: Path(s).read_bytes() for s in sys.argv[4:]}
good = [x for x in diag.read_bytes().splitlines() if b'zero recovery/diagnostics and lossless' in x]
assert len(good) == len(inputs) == 100
r=[]
for z in rust.read_text().splitlines():
    if not z.startswith('ROW\t'): continue
    _,f,i,kind,rawa,rawb,a,b,_=z.split('\t')
    assert rawa==a and rawb==b,(f,i,kind,rawa,rawb,a,b)
    data=inputs[f][int(a):int(b)]
    r.append(f'ROOT\t{f}\t{i}\t{a}\t{b}\t{data.hex()}\n')
r=''.join(r).encode('ascii')
l=lean.read_bytes()
assert r==l
print(f'FILES\t{len(inputs)}\t{sum(len(x) for x in inputs.values())}')
print(f'EXACT-ROOTS\t{r.count(bytes([10]))}\t{sha256(r).hexdigest()}')
c=b''.join(f.encode()+b'\0'+inputs[f] for f in sorted(inputs))
print('SOURCE-SHA256\t'+sha256(c).hexdigest())
