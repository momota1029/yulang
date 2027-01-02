"""Linux page-cache residency of the two binaries. Do not touch mapped pages."""
import ctypes as c
import mmap
from pathlib import Path
import sys

d = Path(sys.argv[1]).resolve()
lib = c.CDLL(None, use_errno=True)
page = mmap.PAGESIZE
print("version,bytes,pages,resident_pages")
for name in ["before", "after"]:
    with (d/name).open("rb") as f, mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_COPY) as m:
        pages = (len(m)+page-1)//page
        v = (c.c_ubyte * pages)()
        address = c.c_void_p(c.addressof(c.c_char.from_buffer(m)))
        if lib.mincore(address, c.c_size_t(len(m)), v):
            raise OSError(c.get_errno())
        print(name, len(m), pages, sum(x & 1 for x in v), sep=",")
