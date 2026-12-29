"""Compare monotone inputs including ties, a late rise, and general keys."""
import os
from pathlib import Path
import runpy
import sys
from tempfile import TemporaryDirectory

D = Path(__file__).resolve().parent
sys.path.insert(0, str(D.parent / "2026-12-29-ascending-order"))
import probe

library = runpy.run_path(str(D.parent / "2026-12-29-ascending-order/measure.py"))["prepare"]

TAIL = "    else: merge_from $prefix xs\n"
STRICT = r"""    else if $prefix == 1 and xs[n-1] < xs[0]:
        my $down = true
        for i in 2..<n:
            if not (xs[i] < xs[i-1]):
                &down = false
                last
        if $down: (0..<n).map: \i -> n-1-i
        else: merge_from $prefix xs
"""
BOTH = r"""    else if xs[n-1] < xs[0] and xs[0] == xs[$prefix-1]:
        my $down = true
        my $strict = $prefix == 1
        for i in ($prefix+1)..<n:
            if xs[i-1] < xs[i]:
                &down = false
                last
            if xs[i-1] == xs[i]: &strict = false
        if not $down: merge_from $prefix xs
        else if $strict: (0..<n).map: \i -> n-1-i
        else: reverse_groups xs
"""
GROUPS = """
my reverse_groups xs =
    my n = builtin::length xs
    my $ids:array int = [..(0..<n)]
    my $left = 0
    for i in 0..<n:
        if i > 0 and xs[i] < xs[i-1]: &left = i
        &ids[n-1-i] = $left
    my $previous = -1
    my $offset = 0
    for k in 0..<n:
        my first = $ids[k]
        if not (first == $previous):
            &previous = first
            &offset = first-k
        &ids[k] = k+$offset
    $ids
"""


def variant(src, name):
    if name == "before":
        return src
    assert src.count(TAIL) == 1
    if name == "strict":
        return src.replace(TAIL, STRICT + TAIL)
    assert name in ("groups", "both", "gated", "sides")
    body = BOTH
    if name == "gated":
        body = body.replace("xs[0] == xs[$prefix-1]:", "xs[0] == xs[$prefix-1] and not (xs[$prefix] < xs[n-1]) and not (xs[n-2] < xs[n-1]):")
    if name == "sides":
        start = body.index("        for i in ")
        stop = body.index("        if not $down:")
        body = body[:start] + """        for k in 0..<(builtin::int_div (n-$prefix) 2):
            my i = $prefix+1+k
            my j = n-1-k
            if xs[i-1] < xs[i] or xs[j-1] < xs[j]:
                &down = false
                last
            if xs[i-1] == xs[i] or xs[j-1] == xs[j]: &strict = false
""" + body[stop:]
    if name == "groups":
        body = "".join(line for line in body.splitlines(True) if "strict" not in line)
    return src.replace(TAIL, body + TAIL + GROUPS)


def task(folder, key, mode):
    what, pattern, size = key.split("-")
    n = int(size)
    if pattern == "blocks":
        expr = f"builtin::int_div ({n}-i) 7"
        xs = [(n-i)//7 for i in range(n)]
    elif pattern == "rise":
        expr = f"if i == {n-1}: 4 else: {n}-i"
        xs = [n-i for i in range(n-1)] + [4]
    elif pattern == "inner":
        expr = f"if i == {n-8}: 12 else: {n}-i"
        xs = [12 if i == n-8 else n-i for i in range(n)]
    elif pattern == "initial":
        expr = "-(std::int::mod(i*i*313+17*i,1021))"
        xs = [-((i*i*313+17*i) % 1021) for i in range(n)]
    else:
        return library(folder, key, mode)
    assert what == "order"
    src = folder / f"{key}.yu"
    src.write_text(rf"""use std::stats::*
my xs = (0..<{n}).map: \i -> (({expr})-448)*0.25
say 0
my p = order xs
say 1
say p
""")
    out = src.with_suffix(".out")
    out.write_text(f"0\n1\n{sorted(range(n), key=xs.__getitem__)}\n")
    return src, out


def extract(path):
    full = path.read_text()
    source = full[full.index("pub order("):full.index("// Zero-based permutation")]
    return (source.replace("pub order(", "my order(").replace("    check_values xs\n", "")
            .replace("our stable_order", "my stable_order"))


def run(task, variant):
    probe.balance.COUNT = 16
    if len(sys.argv) == 2:
        probe.balance.report(Path(sys.argv[1]))
    elif sys.argv[1] == "--inputs":
        for key in sys.argv[3:]:
            task(Path(sys.argv[2]), key, "prepared")
    elif sys.argv[1] == "--measure":
        os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
        with TemporaryDirectory() as tmp:
            probe.balance.measure(Path(tmp), list(map(Path, sys.argv[2:4])),
                                  [("prepared", key) for key in sys.argv[4:]], task)
    else:
        source = extract(Path(sys.argv[2]))
        def prepare(folder, name, key):
            src, out = task(folder, key, "prepared")
            text = src.read_text().replace("use std::stats::*\n", variant(source, name))
            path = folder / f"{key}-{name}.yu"
            path.write_text(text)
            return path, out

        probe.prepare = prepare
        probe.LOOPS = tuple(sys.argv[3].split(":"))
        probe.CASES = sys.argv[4:]
        os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
        with TemporaryDirectory() as tmp:
            probe.samples(Path(tmp), Path(sys.argv[1]).resolve())


if __name__ == "__main__":
    run(task, variant)
