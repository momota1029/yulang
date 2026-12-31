"""Vary the shape of strict rows and their consumers, keeping the input pairs fixed."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "2026-12-30-map-and-text"))
import paired


def prepare(folder, n):
    folder.mkdir(parents=True, exist_ok=True)
    source = f"my xs = (0..<{n}).map: \\i -> (i,i+1)\n"
    probes = (0, n//2, n-1)
    read = f"say: (ys[0],ys[{n//2}],ys[{n-1}])"

    def case(key, text, answer):
        (folder / (key + ".yu")).write_text(source + text + "\n")
        (folder / (key + ".out")).write_text(f"{answer}\n")

    rows = [[i] if i % 2 == 0 else [i+1, i] for i in range(n)]
    prefix = r"my ys = xs.map: \(x,y) -> if std::int::mod x 2 == 0: [x] else: [y,x]" + "\n"
    case("alternate", prefix + read, tuple(rows[i] for i in probes))
    case("nested_fold", prefix + r"""my add s row = row.fold s \t x -> t+x
say: ys.fold 0 add""", sum(sum(r) for r in rows))
    case("length", prefix + r"say: ys.fold 0 \s row -> s+builtin::length row", sum(map(len, rows)))
    case("head", prefix + r"say: ys.fold 0 \s row -> s+row[0]", sum(r[0] for r in rows))
    case("indexed", prefix + r"""my pick row = if builtin::length row == 2: row[1] else: row[0]
say: ys.fold 0 \s row -> s+pick row""", sum(r[-1] for r in rows))
    case("remap", prefix + r"""my zs = ys.map: \row -> if row[0] < 8: row else: [row[0],0,1]
say: zs.fold 0 \s row -> s+builtin::length row""",
         sum(len(r) if r[0] < 8 else 3 for r in rows))
    case("nested", r"my ys = xs.map: \(x,y) -> if x < 5: ([(x,y)],y) else: ([(y,x),(x,x)],x)" +
         "\n" + read, tuple(([(i,i+1)],i+1) if i<5 else ([(i+1,i),(i,i)],i) for i in probes))
    case("record", r"""my ys = xs.map: \(x,y) -> if x < 5: {z:x,r:[y]} else: {r:[y,x],z:y}
say: ys.fold 0 \s row -> s+row.z+row.r[0]""",
         sum((i if i<5 else i+1)+i+1 for i in range(n)))
    case("empty", r"my ys = xs.map: \(x,y) -> if x < 5: [] else: [x,y]" + "\n" + read,
         tuple([] if i<5 else [i,i+1] for i in probes))
    case("overflow", r"""my ys = xs.map: \(x,y) -> if x < 1: [y] else: [x,(9223372036854775807-x)+1]
say: ys.fold 0 \s row -> s+row[0]""", 1 + sum(range(n)))
    for name, threshold in [("resume", 3*n), ("cut", n//2)]:
        case(name, rf"""act out:
    our give: int -> int
my run rows =
    my ys = rows.map: \(x,y) -> if std::int::mod x 2 == 0: [x] else: [x,out::give y]
    ys.fold 0 \s row -> s+builtin::length row
my total(x:[out] _, s:int) = catch x:
    out::give v, k -> if v < {threshold}: total(k (v+s), s+1) else: s
    ans -> ans+s
say: total(run xs, 0)""", n+2*(n//2) if name == "resume" else (threshold-1)//2)


if __name__ == "__main__":
    root = Path(sys.argv[1]).resolve()
    paired.engines = ("base", "jit")
    if "--prepare" in sys.argv:
        prepare(root / "cases", 4096)
        prepare(root / "small", 131)
    elif root.is_dir():
        paired.measure(root, 12)
    else:
        paired.report(root, 12)
