"""Compare the complete uncompressed streams of two locally generated records."""
import hashlib
import re
from pathlib import Path
import sys
import zlib

def tape(directory):
    path, = Path(directory).rglob("*.yuc")
    data = path.read_bytes()
    assert data.startswith(b"YUPRINT7")
    # Only count a zlib member that consumes the whole remainder before the MAC
    # and produces exactly the preceding length, bounded as in tape::decode.
    for match in re.finditer(rb"\x78[\x01\x5e\x9c\xda]", data):
        pos = match.start()
        size = int.from_bytes(data[pos-4:pos], "little")
        if not 0 < size <= 16 * 1024**2:
            continue
        packed = data[pos:-32]
        decoder = zlib.decompressobj()
        try:
            raw = decoder.decompress(packed, size+1)
        except zlib.error:
            continue
        if decoder.eof and not decoder.unused_data and len(raw)==size:
            print(len(data), len(packed), size, packed.count(b"\x00\x00\xff\xff"),
                  hashlib.sha256(raw).hexdigest())
            return raw
    raise ValueError("missing print stream")

assert tape(sys.argv[1]) == tape(sys.argv[2])
