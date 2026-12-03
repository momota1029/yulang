#!/usr/bin/env python3
"""Independent raw byte reference: standard UTF-8 validation and byte split."""
from itertools import product
from pathlib import Path
from hashlib import sha256
import json,sys

def reference(b:bytes):
    try:
        b.decode('utf-8',errors='strict')
    except UnicodeDecodeError:
        return None
    if b == b'\n':
        return []
    if not b.endswith(b'\n'):
        return None
    pieces=b[:-1].split(b'\n\n')
    if any(not w or w.endswith(b'\n') for w in pieces):
        return None
    dest=[];i=0
    for w in pieces:
        j=i+len(w)
        dest.append({'lo':i,'hi':j,'text':w.decode('utf-8')})
        i=j+2
    return dest

alphabet=[b'a',b'\n',b'\r','雪'.encode(),'🙂'.encode()]
case=dict.fromkeys(b''.join(v) for n in range(6) for v in product(alphabet,repeat=n))
case.update(dict.fromkeys(bytes([bad])+tail for bad in range(128,256)
            for tail in (b'',b'\n',b'\x80\n',b'\x80\x80\n',b'\x80\x80\x80\n')))
samples=[{'octets':list(x),'expected':reference(x)} for x in case]
data=(json.dumps(samples,ensure_ascii=False,separators=(',',':'))+'\n').encode()
Path(sys.argv[1]).write_bytes(data)
print('REFERENCE\t'+str(len(samples))+'\t'+sha256(data).hexdigest())
