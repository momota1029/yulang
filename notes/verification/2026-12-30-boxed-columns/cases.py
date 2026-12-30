"""Generate independent register and Script comparisons in a new directory."""
import sys
from pathlib import Path

root = Path(sys.argv[1])
root.mkdir()


def put(name, text):
    (root / f"{name}.yu").write_text(text + "\n")


prefix = r"""my f (s: str) =
    my b = std::text::str::to_bytes s
    (0..<b.len).fold 0 \c i ->
        my x = std::text::bytes::index_raw b i
        """
for n in [0, 1, 9, 255, 256, 257, 4097]:
    for k, source in enumerate(['"q"', '"aいé"', '"é🌷"']):
        put(f"sum-{k}-{n}", prefix + f"c+x\nsay: f ({source}.repeat {n})")

put("vowels", prefix + """if x == 97 or x == 101 or x == 105 or x == 111 or x == 117: c+1 else: c
say: f ("the quick brown fox jumps over the lazy dog ".repeat 200)""")
put("again", prefix + """c + x
say: f ("い".repeat 502)
say: f ("aa".repeat 753)
say: f ("z".repeat 1505)
say: f ""
""")
put("join", r"""my a = std::text::str::to_bytes ("β".repeat 157)
my b = std::text::str::to_bytes ("x".repeat 361)
my c = a.concat b
say: c.to_utf8_lossy
say: (0..<c.len).fold 0 \s i -> s + std::text::bytes::index_raw c i""")
for name, index in [("order", "i"), ("back", "895-i"), ("short", "i+1"),
                    ("negative", "i-1"), ("mod", "std::int::mod i 19")]:
    put(name, rf"""my item (a: list int) (k: int) = a[k]
my sum (xs: list int) =
    (0..<896).fold 0 \s i -> s + item xs ({index})
say: sum ((0..<896).map \i -> i+2)""")
put("overflow", r"""my at (xs: list int) i = xs[i]
my xs = (0..<514).map \i -> i+1
say: (0..<514).fold 9223372036854775806 \s i -> s + at xs i""")
