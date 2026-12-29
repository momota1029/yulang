"""Recode the already validated tapes for an independent check of the new writer."""
from pathlib import Path
from struct import iter_unpack, pack
import sys


def decode(data):
    words = iter(x for x, in iter_unpack("<H", data))
    for tag in words:
        mask = 15 if tag >= 0x8000 else 0x7fff
        n = tag & mask
        if n == mask:
            n = next(words) | next(words) << 16
        yield tag & ~mask, n


def encode(code):
    used = {n for tag, n in code if not tag}
    dense = {n: index for index, n in enumerate(sorted(used))}
    size = depth = definitions = 0
    body = bytearray()
    for tag, n in code:
        if tag == 0:
            assert n < definitions
            n = dense[n]
            mask = 0x7fff
        else:
            if tag >= 0xc000:
                depth -= n
                assert depth >= 0
            if definitions in used:
                tag |= 8
            definitions += 1
            mask = 7
        depth += 1
        size = max(size, depth)
        body.extend(pack("<H", tag | min(mask, n)))
        if n >= mask:
            body.extend(pack("<H", min(0xffff, n)))
            if n >= 0xffff:
                body.extend(pack("<I", n))
    assert depth == 1
    return pack("<II", len(dense), size) + body


if __name__ == "__main__":
    folder = Path(sys.argv[2])
    folder.mkdir()
    for p in Path(sys.argv[1]).glob("*.cst"):
        (folder / p.name).write_bytes(encode(list(decode(p.read_bytes()))))
