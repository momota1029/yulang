"""Additional comparisons of consumers with the same strict range producer."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "2026-12-30-map-and-text"))
import paired


def prepare(root):
    dest = root / "cases"
    dest.mkdir(parents=True)
    n = 4096
    source = f"my xs = (0..<{n}).map: \\i -> (i,i+1)\n"

    def case(name, body, expected):
        (dest / (name + ".yu")).write_text(source + body)
        (dest / (name + ".out")).write_text(f"{expected}\n")

    case("generate", "say: builtin::length xs\n", n)
    case("loop", """my run rows =
    my $s = 0
    for (x,y) in rows: &s += x+y
    $s
say: run xs
""", n * n)
    case("indexed", f"""my step s i =
    my (x,y) = xs[std::int::mod (i*73) {n}]
    s+x+y
say: (0..<{n}).fold 0 step
""", n * n)
    for name, cut in [("resume", 2*n), ("stop", n)]:
        case(name, rf"""act out:
    our give: int -> int
my run rows =
    my ys = rows.map: \(x,y) -> out::give (x+y)
    ys.fold 0 \s x -> s+x
my total(x:[out] _, s:int) = catch x:
    out::give v, k -> if v < {cut}: total(k (v+s), s+1) else: s
    ans -> ans+s
say: total(run xs, 0)
""", n * n + n * (n-1) // 2 + n if cut == 2*n else n // 2)
    case("retain", r"""my ys = xs.map: \p -> [p]
say: (ys[0],ys[2048],ys[4095])
""", ([(0, 1)], [(2048, 2049)], [(4095, 4096)]))


if __name__ == "__main__":
    path = Path(sys.argv[1]).resolve()
    paired.engines = ("base", "jit")
    if "--prepare" in sys.argv:
        prepare(path)
    elif path.is_dir():
        paired.measure(path, 6)
    else:
        paired.report(path, 6)
