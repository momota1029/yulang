"""Test one extra adjacency scan, and a variant that checks the ends first."""
from pathlib import Path
import runpy

D = Path(__file__).resolve().parent
other = runpy.run_path(str(D.parent / "2026-12-29-descending-order/direction.py"))

JOIN = """
my join_or_merge prefix xs =
    my n = builtin::length xs
    my $pair = true
    for i in (prefix+1)..<n:
        if xs[i] < xs[i-1]:
            &pair = false
            last
    if $pair: merge_pair prefix xs
    else: merge_from prefix xs

my merge_pair mid xs =
    my n = builtin::length xs
    my $i = 0
    my $j = mid
    my $ids:array int = [..(0..<n)]
    for k in 0..<n:
        if $i < mid and ($j == n or not (xs[$j] < xs[$i])):
            &ids[k] = $i
            &i += 1
        else:
            &ids[k] = $j
            &j += 1
    $ids
"""
GUARD = """    if prefix+1 < n and (xs[prefix+1] < xs[prefix] or xs[n-1] < xs[n-2] or xs[n-1] < xs[prefix]):
        merge_from prefix xs
    else:
"""


def variant(src, name):
    if name == "before":
        return src
    assert name in ("join", "guarded")
    split = src.index("\n// Compare in the source type")
    before = src[:split].replace("merge_from $prefix xs", "join_or_merge $prefix xs")
    body = JOIN
    if name == "guarded":
        a = body.index("    my $pair")
        b = body.index("\nmy merge_pair")
        body = (body[:a] + GUARD +
                "".join("    "+line for line in body[a:b].splitlines(True)) + body[b:])
    return before + body + src[split:]


def task(folder, key, mode):
    what, pattern, size = key.split("-")
    n = int(size)
    m = n//2
    if pattern == "front":
        expr = "if i == 0: 7 else: builtin::int_div i 4"
        keys = [7] + [i//4 for i in range(1,n)]
    elif pattern == "rotation":
        expr = f"std::int::mod(i+{m},{n})"
        keys = [(i+m)%n for i in range(n)]
    elif pattern == "overlap":
        expr = f"builtin::int_div (std::int::mod(i,{m})) 4"
        keys = [i % m // 4 for i in range(n)]
    elif pattern == "again":
        expr = f"if i == {n-1}: -1 else: std::int::mod(i,{m})"
        keys = [i % m for i in range(n-1)] + [-1]
    else:
        return other["task"](folder, key, mode)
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
    out.write_text(f"0\n1\n{sorted(range(n), key=keys.__getitem__)}\n")
    return src, out


if __name__ == "__main__":
    other["run"](task, variant)
