"""Recover the two rejected prototypes from the chosen two-pass version."""
from pathlib import Path
from shutil import copytree
import sys
import textwrap

root = Path(sys.argv[1])
p = Path("lib/std/stats/order.yu")
s = (root / "solid" / p).read_text()
start = s.index("    // Finite sorted endpoints")
end = s.index("\npub frequencies(", start)
body = s.index("        my $out = ids", s.index("    else:", start))
fill = s.index("        my $out = ids", start)
branch = s.index("    else:", fill)
for name, version in [
    ("ranks", s[:start] + textwrap.indent(textwrap.dedent(s[body:end]), "    ") + s[end:]),
    ("tied", s[:fill] + "        (0..<n).map: \\_ -> value\n" + s[branch:]),
]:
    copytree(root / "solid", root / name, symlinks=True)
    (root / name / p).write_text(version)
