"""Keep the same pair input. Vary what survives and how it is consumed."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "2026-12-30-map-and-text"))
import paired


def prepare(root, n=4096):
    dest = root / "cases"
    dest.mkdir(parents=True)
    source = f"my xs = (0..<{n}).map: \\i -> (i,i+1)\n"

    def write(name, code, result):
        (dest / (name + ".yu")).write_text(source + code + "\n")
        (dest / (name + ".out")).write_text(f"{result}\n")

    first, middle, last = 0, n // 2, n - 1
    probes = (first, middle, last)
    read = f"say: (ys[0],ys[{middle}],ys[{last}])"
    write("retain", r"my ys = xs.map: \p -> [p]" + "\n" + read,
          tuple([(i, i + 1)] for i in probes))
    write("triple", r"my ys = xs.map: \(x,y) -> (y,x,x+y)" + "\n" + read,
          tuple((i + 1, i, 2*i+1) for i in probes))
    write("record", r"my ys = xs.map: \(x,y) -> {point:[(y,x)], n:x+y}" +
          f"\nsay: (ys[0].point,ys[{middle}].n,ys[{last}].point)",
          ([(1,0)], 2*middle+1, [(n,n-1)]))
    write("record_fold", r"""my ys = xs.map: \(x,y) -> {left:x,right:y}
say: ys.fold 0 \s row -> s+3*row.right-row.left""",
          sum(3*(i+1)-i for i in range(n)))
    write("nested", r"""my ys = xs.map: \(x,y) -> [(x+y,y),(x,x+y)]
my trim items = case items:
    [_,..inside,_] -> inside
    _ -> []
my unpack row =
    my (a,b) = row[0]
    my (c,d) = row[1]
    (a+c,b+d)
my zs = (trim (trim ys)).map unpack
say: zs.fold 1 \s (x,y) -> s+x*7+y""",
          1+sum((3*i+1)*7+3*i+2 for i in range(2, n-2)))
    write("many", r"my ys = xs.map: \(x,y) -> [(x,x),(y,y),(x,y),(y,x)]" +
          "\n" + read, tuple([(i,i),(i+1,i+1),(i,i+1),(i+1,i)] for i in probes))
    write("boxed", r"my ys = xs.map: \(x,y) -> if x < 12: [x] else: [x,y]" +
          "\n" + read, tuple([i] if i < 12 else [i,i+1] for i in probes))
    write("nonlinear", f"my ys = (0..<{n}).map: \\i -> (i*i,i+1)\n" + read,
          tuple((i*i,i+1) for i in probes))


if __name__ == "__main__":
    path = Path(sys.argv[1]).resolve()
    paired.engines = ("base", "jit")
    if "--prepare" in sys.argv:
        prepare(path)
    elif path.is_dir():
        paired.measure(path, 8)
    else:
        paired.report(path, 8)
