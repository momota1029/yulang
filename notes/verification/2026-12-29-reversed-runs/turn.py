"""Re-use a reversed prefix or directly merge two strict descending runs."""
from pathlib import Path
import runpy

D = Path(__file__).resolve().parent
pairs = runpy.run_path(str(D.parent / "2026-12-29-two-runs/adjacent.py"))

BACKWARD = """
my descending_pair prefix mid xs =
    my n = builtin::length xs
    if mid+1 < n and not (xs[n-1] < xs[mid] and xs[mid+1] < xs[mid] and xs[n-1] < xs[n-2]):
        merge_from prefix xs
    else:
        my $pair = true
        for i in (mid+2)..<(n-1):
            if not (xs[i] < xs[i-1]):
                &pair = false
                last
        if $pair: merge_backward mid xs
        else: merge_from prefix xs

my merge_backward mid xs =
    my n = builtin::length xs
    my $i = mid
    my $j = n
    my $ids:array int = [..(0..<n)]
    for k in 0..<n:
        if $i > 0 and ($j == mid or not (xs[$j-1] < xs[$i-1])):
            &i -= 1
            &ids[k] = $i
        else:
            &j -= 1
            &ids[k] = $j
    $ids
"""


def variant(src, name):
    if name == "before":
        return src
    s = (src.replace(" and not (xs[n-2] < xs[n-1]):", ":")
         .replace("my $down = true", "my $rise = n")
         .replace("&down = false", "&rise = i"))
    a = s.index("        // The suffix starts")
    b = s.index("        else if $strict:", a)
    if name == "seed":
        s = (s[:a] + """        if $rise < n:
            if $rise < n-$rise: merge_from $prefix xs
            else: merge_runs $rise true xs
""" + s[b:])
        s = s.replace("else: reverse_groups xs", "else: reverse_groups n xs")
        a = s.index("my reverse_groups xs")
        b = s.index("// The first run ends", a)
        part = (s[a:b].replace("my reverse_groups xs", "my reverse_groups limit xs")
                .replace("0..<n:", "0..<limit:").replace("&ids[n-1-i]", "&ids[limit-1-i]"))
        s = s[:a] + part + s[b:]
        return (s.replace("my merge_from prefix xs =", """my merge_from prefix xs = merge_runs prefix false xs

my merge_runs prefix flipped xs =""")
                .replace("my $ids: array int = [..(0..<n)]",
                         "my $ids: array int = if flipped: reverse_groups prefix xs else: [..(0..<n)]")
                .replace("my $out: array int = [..(0..<n)]",
                         "my $out: array int = if flipped: $ids else: [..(0..<n)]"))
    if name == "backward":
        s = (s[:a] + """        if $rise < n:
            if $strict: descending_pair $prefix $rise xs
            else: merge_from $prefix xs
""" + s[b:])
        return s.replace("// In reverse order", BACKWARD + "\n// In reverse order")
    if name == "hybrid":
        s = variant(src, "seed")
        s = s.replace("""            if $rise < n-$rise: merge_from $prefix xs
            else: merge_runs $rise true xs""",
                      """            if $strict: descending_pair $prefix $rise xs
            else: use_prefix $prefix $rise xs""")
        helpers = """
my use_prefix prefix mid xs =
    if mid < builtin::length(xs)-mid: merge_from prefix xs
    else: merge_runs mid true xs
""" + BACKWARD.replace("merge_from prefix xs", "use_prefix prefix mid xs")
        return s.replace("// In reverse order", helpers + "\n// In reverse order")
    raise ValueError(name)


def task(folder, key, mode):
    what, shape, size = key.split("-")
    n = int(size)
    half = n//2
    if shape == "turn":
        expr = f"if i < {half}: {n}-i else: {n}-i+{half//2}"
        values = [n-i if i < half else n-i+half//2 for i in range(n)]
    elif shape == "turnties":
        expr = f"if i == {n-8}: 12 else: builtin::int_div ({n}-i) 3"
        values = [12 if i == n-8 else (n-i)//3 for i in range(n)]
    elif shape == "noise":
        expr = f"if i < {n-31}: {n}-i else: std::int::mod (i*i*13+5*i) 77"
        values = [n-i if i < n-31 else (i*i*13+5*i) % 77 for i in range(n)]
    elif shape == "short":
        expr = f"if i < 4: {n}-i else: {n}-i+3"
        values = [n-i if i < 4 else n-i+3 for i in range(n)]
    else:
        return pairs["task"](folder, key, mode)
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
    out.write_text(f"0\n1\n{sorted(range(n), key=values.__getitem__)}\n")
    return src, out


if __name__ == "__main__":
    pairs["other"]["run"](task, variant)
