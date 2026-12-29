"""Keep both input creation and the selected source outside the measured merge."""
import os
from pathlib import Path
import runpy
import sys
from tempfile import TemporaryDirectory

D = Path(__file__).resolve().parent
sys.path.insert(0, str(D.parent / "2026-12-29-ascending-order"))
import probe

library = runpy.run_path(str(D.parent / "2026-12-29-ascending-order/measure.py"))["prepare"]

# The candidate uses the next output position to detect a new pair of runs.
DIRECT = """        my $i = base
        my $mid = base+$width
        my $j = $mid
        for k in base..<n:
            my end = $mid+$width
            my take_left =
                if $i == $mid: false
                else if not ($j < end and $j < n): true
                else:
                    my a = $ids[$i]
                    my b = $ids[$j]
                    not (xs[b] < xs[a])
            if take_left:
                &out[k] = $ids[$i]
                &i += 1
            else:
                &out[k] = $ids[$j]
                &j += 1
            if k+1 == end:
                &i = end
                &mid = end+$width
                &j = $mid
"""


def variant(s, name):
    if name == "before":
        return s
    start, stop = s.index("        my $left = base"), s.index("        my previous = $ids")
    body = DIRECT
    if name == "derived":
        body = (body.replace("        my $j = $mid\n", "")
                .replace("            my end", "            my j = k-$i+$mid\n            my end")
                .replace("                &j += 1\n", "")
                .replace("                &j = $mid\n", "")
                .replace("$j", "j"))
    elif name == "limit":
        body = (body.replace("        for k in", """        my $stop = if base+span < n: base+span else: n
        for k in""")
                .replace("            my end = $mid+$width\n", "")
                .replace("not ($j < end and $j < n)", "not ($j < $stop)")
                .replace("if k+1 == end:", """if k+1 == $stop:
                my end = $stop
                &stop = if end+span < n: end+span else: n"""))
    else:
        assert name == "direct"
    return s[:start]+body+s[stop:]


def prepare(folder, name, key):
    src, out = library(folder, key, "prepared")
    text = src.read_text().replace("use std::stats::*\n", variant(source, name))
    path = folder / f"{key}-{name}.yu"
    path.write_text(text)
    return path, out


if __name__ == "__main__":
    probe.balance.COUNT = 16
    if len(sys.argv) == 2:
        probe.balance.report(Path(sys.argv[1]))
    else:
        full = Path(sys.argv[2]).read_text()
        source = full[full.index("pub order("):full.index("// Zero-based permutation")]
        source = (source.replace("pub order(", "my order(").replace("    check_values xs\n", "")
                  .replace("our stable_order", "my stable_order"))
        probe.prepare = prepare
        probe.LOOPS = tuple(sys.argv[3].split(":")) if ":" in sys.argv[3] else ("before", sys.argv[3])
        probe.CASES = sys.argv[4:]
        os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
        with TemporaryDirectory() as tmp:
            probe.samples(Path(tmp), Path(sys.argv[1]).resolve())
