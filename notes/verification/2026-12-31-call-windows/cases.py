"""Inputs with and without a live user of a previous list."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / '2026-12-31-tree-folds'))
from trees import emit

folder = Path(sys.argv[1]) / "cases"
add = "my add xs i = xs+[i]\n"
steps = {
    "inner": "my step xs i = (xs+[i])+[i+1]",
    "helper": "my step xs i = (add xs i)+[i+1]",
    "two": "my step xs i = add (add xs i) (i+1)",
    "callback": "my use_add f xs i = (f xs i)+[i+1]\nmy step xs i = use_add add xs i",
    "partial": "my step xs i =\n    my put = add xs\n    (put i)+[i+1]",
    "typed": "my typed(xs: list int, i: int) = xs+[i]\nmy step xs i = (typed xs i)+[i+1]",
}
for name, step in steps.items():
    for n in ([256, 1024, 4096] if name in ("helper", "two") else [1024]):
        emit(folder, f"{name}-{n}", add + step + f"""
my xs = (0..<{n}).fold [] step
say: (builtin::length xs) + xs[0] + xs[1] + xs[{2*n-2}] + xs[{2*n-1}]""", 4*n)

emit(folder, "saved", add + """my step (xs, saved) i =
    my ys = add xs i
    if i == 111: (ys, xs)
    else: (ys, saved)
my (out, kept) = (0..<256).fold ([], []) step
say: (builtin::length kept)*10000+(builtin::length out)*10+kept[110]""", 111*10000+256*10+110)
emit(folder, "retained", add + """my step (xs, total) i =
    my ys = add xs i
    (ys,total+(builtin::length xs))
my (out, total) = (0..<256).fold ([],0) step
say: (builtin::length out) + total""", sum(range(257)))

emit(folder, "explicit", """my call(f:int -> [_] int, i:int) = f i
my inc i = i+1
my run n = (0..<n).fold 0: \\s i -> s+call(inc,i)
say: run 8192""", sum(range(1, 8193)))
emit(folder, "resumed", """act ask:
    our get: () -> int
my add xs i = xs+[i]
my work xs = (add xs (ask::get())) + [4]
my result = catch work [1,2]:
    ask::get(), k -> k 5 + k 7
say: (builtin::length result)*100+result[2]*10+result[6]""", 857)
emit(folder, "same", add + """my two xs ys = (add xs 7,ys)
my again xs =
    my (next,old) = two xs xs
    (builtin::length next)*10+(builtin::length old)
say: again [1,2,3]""", 43)
emit(folder, "open", add + """my step xs i =
    if i < 64: (add xs i)+[i+1]
    else: (add xs (i-1))+[i]
my out = (0..<1024).fold [] step
say: (builtin::length out)+out[127]+out[128]+out[2047]""", 2048+64+63+1023)
emit(folder, "captured", """my make a =
    my extend xs i = xs+[a+i]
    my step xs i = (extend xs i)+[i]
    (0..<1024).fold [] step
my out = make 7
say: (builtin::length out)+out[0]+out[2046]+out[2047]""", 2048+7+1030+1023)
