"""Verify symbol bytes across layout variants. Pass the executables as arguments."""
import hashlib
from pathlib import Path
from subprocess import check_output
import sys

def sha(data):
    return hashlib.sha256(data).hexdigest()

def inspect(path):
    sections = check_output(["readelf", "-SW", path], text=True).splitlines()
    [text] = [s.split() for s in sections if " .text " in s]
    start, offset, size = (int(x,16) for x in text[3:6])
    with open(path, "rb") as exe:
        exe.seek(offset)
        data = exe.read(size)
    assert len(data) == size
    syms = check_output(["nm", "-SC", path], text=True).splitlines()
    print(Path(path).name, ".text", hex(start), start%4096, size, sha(data), sep="\t")
    targets = [
        ("portable", "::machine::ssa::portable::run"),
        ("machine", "::machine::Machine<false>>::run::<"),
        ("entry", "::machine::execute::<false>"),
    ]
    if Path(path).name.startswith('jit-'):
        targets.append(("append", "::block::append::Append>::run"))
    for label, suffix in targets:
        [symbol] = [s.split() for s in syms if (suffix in s if label=="machine" else s.endswith(suffix))]
        address, n = (int(x,16) for x in symbol[:2])
        index = address - start
        assert 0 <= index and n > 0 and index+n <= size
        digest = sha(data[index:index+n])
        print(Path(path).name, label, hex(address), address%4096, n, digest, sep="\t")
        yield label, (address, n, digest)

print("image\tfunction\taddress\tpage_offset\tbytes\tsha256")
reference = dict(inspect(sys.argv[1]))
for path in sys.argv[2:]:
    variant = dict(inspect(path))
    shifts = set()
    for k, (a,n,h) in variant.items():
        base, length, digest = reference[k]
        assert (n,h)==(length,digest), f"{path}: {k} code differs"
        shifts.add(a-base)
    assert len(shifts)==1 and 0 not in shifts, f"{path}: unexpected address change"
