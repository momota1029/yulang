"""Generate strict pair traversals and compute their answers in Python."""
from pathlib import Path
import sys


def prepare(folder, n):
    folder.mkdir(parents=True, exist_ok=True)
    rows = [(i * 233 % 1021, i + 1) for i in range(n)]
    source = f"my xs = (0..<{n}).map: \\i -> (std::int::mod (i*233) 1021, i+1)\n"

    def write(name, body, answer):
        (folder / f"{name}.yu").write_text(source + body)
        (folder / f"{name}.out").write_text(f"{answer}\n")

    total = sum(k + v for k, v in rows)
    dot = sum(k * v for k, v in rows)
    write("scan", """my add s (k,v) = s+k+v
say: xs.fold 0 add
""", total)
    write("dot", """my add s (k,v) = s+k*v
say: xs.fold 0 add
""", dot)
    write("captured", r"""my weighted scale =
    xs.fold 0: \s (k,v) -> s+scale*k+v
say: weighted 7
""", sum(7 * k + v for k, v in rows))
    write("repeat", """my add s (k,v) = s+k+v
my product s (k,v) = s+k*v
my first = xs.fold 0 add
my second = xs.fold first product
say: xs.fold second add
""", 2 * total + dot)

    write("remap", """my transform (k,v) = (3*v-k, k+v)
my add s (a,b) = s+a*5+b
my ys = xs.map transform
say: ys.fold 0 add
""", sum(16 * v - 4 * k for k, v in rows))
    write("scalar", r"""my ys = xs.map: \(k,v) -> 3*k+v
say: ys.fold 0 \s x -> s+x
""", sum(3 * k + v for k, v in rows))
    write("swap", """my flip (k,v) = (v,k)
my add s (a,b) = s+a*7+b
my ys = xs.map flip
say: ys.fold 0 add
""", sum(7 * v + k for k, v in rows))

    a, b = 1, 2
    running = 0
    for k, v in rows:
        a, b = b + k, a + v
        running = (running + 7 * k + v) // 3
    write("carry", """my step (a,b) (k,v) = (b+k, a+v)
say: xs.fold (1,2) step
""", (a, b))
    write("divide", """my step s (k,v) = std::int::div (s+7*k+v) 3
say: xs.fold 0 step
""", running)
    write("negative", """my step s (k,v) = s-k*v
say: xs.fold (-13) step
""", -13 - dot)
    write("slice", """my trim items = case items:
    [_, ..inside, _] -> inside
    _ -> []
my window = trim (trim xs)
my add s (k,v) = s+k*3+v
say: window.fold 0 add
""", sum(3 * k + v for k, v in rows[2:-2]))
    write("branch", """my step s (k,v) = if k < v: s+v-k else: s+k-v
say: xs.fold 0 step
""", sum(abs(k - v) for k, v in rows))


if __name__ == "__main__":
    root = Path(sys.argv[1])
    prepare(root / "cases", 4096)
    prepare(root / "small", 17)
