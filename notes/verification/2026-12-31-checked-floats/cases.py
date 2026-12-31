"""Build mixed-numeric examples with independent expected results."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / '2026-12-31-tree-folds'))
from trees import emit, fold

out = Path(sys.argv[1]) / 'compare'
n = 8192
total = sum(range(n))
emit(out, "partial", """my plus a (s: float) (x: float) = s+x+a
say: (0..<8192).fold 0.5 (plus 0.0)""", total + 0.5)
emit(out, "closed", """my plus (s: float) (x: float) = s+x
say: (0..<8192).fold 0.5 plus""", total + 0.5)
emit(out.parent / "cases", "short", """my plus a (s: float) (x: float) = s+x+a
say: (0..<131).fold 0.5 (plus 0.0)""", sum(range(131)) + 0.5)
emit(out, "int", """my plus a s x = s+x+a
say: (0..<8192).fold 1 (plus 0)""", total + 1)
emit(out, "float", r"""my xs = (0..<8192).map \i -> 1.0*i
my plus a s x = s+x+a
say: xs.fold 0.5 (plus 0.0)""", total + 0.5)
emit(out, "index", r"""my xs = (0..<8192).map \i -> i
my run xs n =
    my $s: float = 0.5
    for i in 0..<n: &s = $s + xs[i]
    $s
say: run xs 8192""", total + 0.5)
emit(out, "tail", """my run f i n s = if i < n: run f (i+1) n (s+f i) else: s
my real (x: float) = x
say: run real 0 8192 0.5""", total + 0.5)
emit(out, "return", r"""my walk xs i n =
    if i < n: xs[i] + walk xs (i+1) n
    else: 0.5
my xs=(0..<8192).map \i -> i
say: walk xs 0 8192""", total + 0.5)
choice = """my x = if 3 > 1: 1 else: 2.0
"""
emit(out, "floor", choice + """my run n =
    my $hits = 0
    for i in 0..<n:
        if x / 0 > i: &hits += 1
    $hits
say: run 8192""", n)
request = """act out:
    our give: int -> int
"""
emit(out, "divisor", choice + request + r"""my sum n = (0..<n).fold 0.5 \s i -> s + x / out::give i
my total(body:[out] _, a:int) = catch body:
    out::give v, k -> total(k 2, a+1)
    ans -> ans+a
say: total(sum 8192, 0)""", 0.5 + n / 2 + n)
emit(out, "reply", request + r"""my add s (x: float) = s+x
my numbers n = (0..<n).fold 0.5 \s i -> add s (out::give i)
my total(x:[out] _, s:int) = catch x:
    out::give v, k -> total(k s, s+1)
    ans -> ans+s
say: total(numbers 8192, 0)""", 0.5 + total + n)
for name, cut in [('cut', 3001), ('retry', 3002)]:
    emit(out, name, request + f"""my run off n =
    my $sum = 0
    for i in 0..<n:
        my v = out::give i
        if v+off > 0.5: &sum += 1
    $sum
my total(x:[out] _, s:int) = catch x:
    out::give v, k -> if v == {cut}: s else: total(k v, s+1)
    ans -> ans+s
say: total(run {2**53-3000} 8192, 0)""", cut)
emit(out, "tree", fold() + """my visit z (v:float) = z+v
my t = build 1 128
say: walk t 0.5 visit""", sum(range(1, 128)) + 0.5)
emit(out, "tree-reply", fold() + request + r"""my real (v:float) = v
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> total(k (v+s), s+1)
    ans -> ans+s
my run t i =
    my visit z v = z + real (out::give v)
    total(walk t 0.5 visit, i)
my t = build 1 128
say: (0..<64).fold 0.5 \s i -> s + run t i""",
     0.5 + sum(0.5 + sum(v + i + v - 1 for v in range(1, 128)) + i + 127 for i in range(64)))
