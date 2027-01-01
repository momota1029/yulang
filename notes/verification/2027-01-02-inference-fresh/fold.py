"""Fold sampled allocation stacks by the innermost relevant frame."""
from collections import Counter
import re
from pathlib import Path
import struct
import subprocess
import sys

p = Path(sys.argv[1])
base = int((p/'info').read_text().split()[0])
stacks = list(struct.iter_unpack('<18Q', (p/'backtrace').read_bytes()))
pcs = {pc for _, *frames in stacks for pc in frames if base < pc < base + 200_000_000}
addresses = ''.join(f'{pc-base-1:x}\n' for pc in pcs)
names = subprocess.check_output(['addr2line','-fC','-e',p/'profile/control'], input=addresses, text=True)
def small(s):
    s = re.sub(r'::h[a-f0-9]{16}$','',s)
    return s.replace("yu_core::effect::nominal::syntax::","").replace("script::rows::","")
syms = dict(zip(pcs, map(small,names.splitlines()[::2]), strict=True))
print(len(stacks), 'samples', len(syms), 'addresses')
for group in ('syntax','graph','leaf'):
    counts=Counter()
    sizes=Counter()
    for size, *frames in stacks:
        labels=[syms[pc] for pc in frames[1:] if pc in syms]
        def accept(label):
            if group=='graph':
                return 'graph::' in label or 'shape::' in label
            if group=='syntax':
                return not label.startswith(('__','<alloc::','alloc::','<core::','core::','hashbrown::','<hashbrown::','std::','<std::','<smallvec::','smallvec::','probe::','<probe::','??'))
            return True
        name = next((s for s in labels if accept(s)), '-')
        counts[name]+=1
        sizes[name]+=size
    print(group)
    for name in dict(counts.most_common(36) + sizes.most_common(15)):
        print(f"{counts[name]:5d} {sizes[name]:9d} {name[:155]}")
