"""Check the two independent ordered tapes, not a shared list of spans."""
from pathlib import Path
import collections
import sys

a, b = (Path(p).read_text().splitlines() for p in sys.argv[1:3])
if a != b:
    import difflib
    print("\n".join(difflib.unified_diff(a, b, fromfile="Lean", tofile="Rust")), file=sys.stderr)
    raise SystemExit(1)
rows = [x.split("\t") for x in a]
assert all(len(r) == 13 for r in rows)
keys = [(r[0], r[1], r[5]) for r in rows]
assert len(keys) == len(set(keys)), "duplicate owner-site certificate"
c = collections.Counter(r[0] for r in rows)
assert len(c) == 12, c
site_counts = collections.Counter(r[5] for r in rows)
for f,o,k,oa,ob,site,node,parent,pa,pb,sa,sb,tok in rows:
    oa,ob,pa,pb,sa,sb = map(int,(oa,ob,pa,pb,sa,sb))
    text = (Path("fixtures") / f).read_bytes()
    assert 0 <= oa <= pa <= sa < sb <= pb <= ob <= len(text),(f,o,site)
    assert text[sa:sb] == tok.encode(), (f,o,site)
print(f"{len(rows)} ordered Rust/Lean owner-CST-parent-span records across {len(c)} files.")
print("Sites:", " ".join(f"{k}={v}" for k,v in sorted(site_counts.items())))
print("Fixture bytes:",sum((Path("fixtures")/x).stat().st_size for x in c))
