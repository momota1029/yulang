"""Generate thirteen timed programs and smaller differential inputs with integer answers."""
from pathlib import Path
from tempfile import TemporaryDirectory
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "2026-12-31-tree-folds"))
from trees import emit, fold, timed, small

OUT = """act out:
    our give: int -> int
"""
TOTAL = """my total(x: [out] _, s: int) = catch x:
    out::give v, k -> total(k (v+s), s+1)
    ans -> ans+s
"""
STEP = """my step z v = z + out::give v
"""


def series(folder, prefix, n, count, declarations=''):
    # A fresh accumulator on every pass. The same tree and callback code
    # may recur with fresh captures, partial arguments, references or tables.
    def example(name, body, answer):
        suffix = f"""my t = build 1 {n+1}
say: (0..<{count}).fold 0: \\s i -> s + run t i
"""
        emit(folder, prefix + name, fold() + "\n" + declarations + body + suffix,
             sum(answer(i) for i in range(count)))

    return example


def repeated(folder, prefix, n, count):
    example = series(folder, prefix, n, count)
    keys = range(1, n+1)
    example("capture", """my run t i =
    my add z v = z+i*v
    walk t i add
""", lambda i: i*(1+sum(keys)))

    example("partial", """my scale factor z v = z+factor*v
my run t i = walk t 1: scale i
""", lambda i: 1+i*sum(keys))

    example("switch", """my add z v = z+v
my squares z v = z+v*v
my run t i =
    my f = if std::int::mod i 2 == 0: add else: squares
    walk t i f
""", lambda i: i+sum(v**(1+i%2) for v in keys))

    example("state", """my run t i =
    my $seen = i
    my add z v =
        &seen = $seen+v
        z+$seen
    my answer = walk t i add
    answer + 3*$seen
""", lambda i: i + sum(i+v*(v+1)//2 for v in keys) + 3*(i+sum(keys)))


def requests(folder, prefix, n, count):
    # The oracle folds over the *ordered keys*, with no tree, VM or
    # continuation machinery. Each send obtains its reply from the old seed.
    example = series(folder, prefix, n, count, OUT)

    def resume(i, delta=1):
        return i + sum(v+i+delta*(v-1) for v in range(1, n+1)) + i+delta*n

    example("resume", TOTAL + STEP + """my run t i = total(walk t i step, i)
""", resume)

    example("tables", TOTAL + STEP + """my other(x: [out] _, s: int) = catch x:
    out::give v, k -> other(k (v+s), s-2)
    ans -> ans+s
my run t i =
    if std::int::mod i 2 == 0: total(walk t i step, i)
    else: other(walk t i step, i)
""", lambda i: resume(i, -2 if i%2 else 1))

    def branch(i):
        z, state = i, i
        for v in range(1, n+1):
            if v <= i:
                z += v
            elif v < 16:
                z, state = z+state+1, state+v
            else:
                z, state = z+state-3, state-v
        return z+state

    example("branch", """my total(x: [out] _, s: int) = catch x:
    out::give v, k -> if v < 16: total(k (s+1), s+v) else: total(k (s-3), s-v)
    ans -> ans+s
my run t i =
    my visit z v = if v > i: z + out::give v else: z+v
    total(walk t i visit, i)
""", branch)

    def cut(i):
        for v in range(1, n+1):
            if v+i-1 > 20:
                return v+i+v-1
        return resume(i)

    example("cut", """my total(x: [out] _, s: int) = catch x:
    out::give v, k -> if s > 20: v+s else: total(k (v+s), s+1)
    ans -> ans+s
""" + STEP + """my run t i = total(walk t i step, i)
""", cut)

    example("stop", """my first(x: [out] _, s: int) = catch x:
    out::give v, _ -> v+s
    ans -> ans+s
my run t i =
    my until z v = if v == 5: out::give z else: z+v
    first(walk t i until, i)
""", lambda i: i+i+sum(range(1, min(5, n+1))))

    example("twice", TOTAL + """my visit z v = z + out::give v + out::give (v*3)
my run t i = total(walk t i visit, i)
""", lambda i: i+4*sum(range(1, n+1))+sum(range(i, i+2*n))+i+2*n)


def boundaries(dest):
    base = fold() + OUT
    keys = range(1, 8)
    tree = "my t = build 1 8\n"

    # An unmatched guard forwards to the outer installation. The inner
    # installation must still receive the next request when it matches.
    emit(dest, "forward", base + STEP + """my outer(x: [out] _) = catch x:
    out::give v, k -> outer: k (v+100)
    ans -> ans
my inner(x: [out] _) = catch x:
    out::give v, k if v == 4 -> inner: k (v+10)
    ans -> ans
""" + tree + "say: outer: inner: walk t 0 step",
         sum(keys)+10+6*100)

    # The callback changes shape even though walk has the same label.
    emit(dest, "alternate", base + TOTAL + STEP + """my square z v = z+v*v
my run t =
    my a = walk t 0 square
    my b = total(walk t 1 step, 2)
    my c = walk t 2 square
    a*1000000 + b*1000 + c
""" + tree + "say: run t", sum(v*v for v in keys)*1000000 +
         (1+sum(2*v+1 for v in keys)+9)*1000 + sum(v*v for v in keys)+2)

    # A late failure must discard the private updates and the handler seed.
    z = 1
    for v in keys:
        z = z*10000 + v+v-1
    emit(dest, "rollback", base + TOTAL + """my run t =
    my $seen = 0
    my add z v =
        &seen = $seen*10+v
        z*10000 + out::give v
    my a = total(walk t 1 add, 0)
    a*100000000+$seen
""" + tree + "say: run t", (z+7)*100000000+1234567)

    # If the handler exits on the fourth request, writes before that
    # request survive. No subsequent node or pending return is visited.
    emit(dest, "cut-state", base + """my first(x: [out] _, s: int) = catch x:
    out::give v, k -> if v == 4: v+s else: first(k v, s+1)
    ans -> ans+s
my run t =
    my $seen = 0
    my add z v =
        &seen = $seen*10+v
        z + out::give v
    my a = first(walk t 0 add, 0)
    a*100000000+$seen
""" + tree + "say: run t", 7*100000000 + 1234)

    # A different kind of overflow occurs during the transition itself.
    seed = 2**63-4
    emit(dest, "seed-overflow", base + TOTAL + STEP + tree +
         f"say: total(walk t 0 step, {seed})", sum(seed+2*v-1 for v in keys)+seed+7)

    # Two captured functions share one exterior cell. Fresh cells with the
    # same relative position are installed on subsequent calls.
    emit(dest, "alias", fold() + """my run t i =
    my $seen = i
    my read n = $seen+n
    my add z v =
        &seen = $seen+v
        z + read v
    my a = walk t 0 add
    a+$seen
""" + tree + "say: run t 3 + run t 11",
         sum(i+sum(keys)+sum(i+v*(v+1)//2+v for v in keys) for i in (3, 11)))

    emit(dest, "unit", fold() + """act log:
    our record: int -> ()
my collect(x: [log] _, s: int) = catch x:
    log::record v, k -> collect(k (), s+v)
    ans -> ans+s
my add z v =
    log::record v
    z+v
""" + tree + "say: collect(walk t 1 add, 7)", 1+7+2*sum(keys))

    emit(dest, "partial-request", base + TOTAL + """my add factor z v = z + out::give (factor*v)
""" + tree + """my run factor = total(walk t 1 (add factor), 0)
say: run 2 + run 7""", sum(1+sum(f*v+v-1 for v in keys)+7 for f in (2, 7)))

    # Reuse the same code on different shapes, including an empty root.
    emit(dest, "roots", fold() + """my add z v = z+v
my run t = walk t 2 add
""" + tree + """my a = build 11 15
say: run t + run tree::leaf + run a + run t""", 4*2+2*sum(keys)+sum(range(11, 15)))

    emit(dest, "no-request", base + TOTAL + """my never_send z v =
    if v > 10: out::give v else: z+v
""" + tree + "say: total(walk t 1 never_send, 7)", 1+7+sum(keys))


def generate(root):
    cases = root / "cases"
    compare = root / "compare"
    with TemporaryDirectory(dir=root) as tmp:
        timed(Path(tmp))
        small(Path(tmp) / "small")
        compare.mkdir()
        for src in (Path(tmp) / "small").iterdir():
            (compare / ("prior-" + src.name)).write_bytes(src.read_bytes())
        cases.mkdir()
        for name in ("chain", "expr", "inorder"):
            for ext in (".yu", ".out"):
                src = Path(tmp) / (name + ext)
                (cases / src.name).write_bytes(src.read_bytes())
    repeated(cases, "", 7, 512)
    requests(cases, "", 31, 32)
    repeated(compare, "small-", 5, 6)
    requests(compare, "small-", 17, 8)
    boundaries(compare)
    names = [p.stem for d in (cases, compare) for p in d.glob("*.yu")]
    assert len(names) == len(set(names)) == 45


if __name__ == "__main__":
    root = Path(sys.argv[1])
    root.mkdir(parents=True, exist_ok=True)
    generate(root)
