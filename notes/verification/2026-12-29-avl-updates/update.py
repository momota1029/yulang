"""Compare private AVL updates inside a checked program and then the public API."""
from pathlib import Path
import os
import re
import sys
from tempfile import TemporaryDirectory

D = Path(__file__).resolve().parent
sys.path.insert(0, str(D.parent / "2026-12-29-column-scans"))
import balance

# Instead of returning a flag, a parent can compare the cached counts.
COUNTS = """my put lt t k v =
    case t:
        empty_node -> node 1 1 k v empty_node empty_node
        node h n x y l r ->
            if lt k x:
                my a = put lt l k v
                if count a == count l: node h n x y a r
                else: balance x y a r
            elsif lt x k:
                my b = put lt r k v
                if count b == count r: node h n x y l b
                else: balance x y l b
            else: node h n k v l r

"""

CACHED = """my balance k v l r =
    my (a, nl) = case l:
        empty_node -> (0,0)
        node h n _ _ _ _ -> (h,n)
    my (b, nr) = case r:
        empty_node -> (0,0)
        node h n _ _ _ _ -> (h,n)
    if a > b + 1:"""

REUSE = """    else:
        my h = if a < b: b else: a
        node (h + 1) (1 + nl + nr) k v l r

"""


def version(src, key):
    put, lookup = src.index("my put "), src.index("my lookup ")
    a, b, c = src[:put], src[put:lookup], src[lookup:]
    if key == "count":
        b = COUNTS
    elif key == "cached":
        b = b.replace("node _ _ x y", "node h n x y").replace(
            "else: grow k v l r", "else: node h n k v l r")
    elif key != "original":
        raise ValueError(key)
    if key in ("cached", "count"):
        a = a.replace("my balance k v l r =\n    if height l > height r + 1:", CACHED)
        a = a.replace("elsif height r > height l + 1:", "elsif b > a + 1:")
        a = a.removesuffix("    else: grow k v l r\n\n") + REUSE
    return a + b + c


def keys(pattern, n):
    if pattern == "new":
        return [f"w{i}" for i in range(n)], r'(0..<N).map: \i -> "w" + i.show'
    if pattern == "one":
        return ["w"]*n, r'(0..<N).map: \i -> "w"'
    p = {"few": 16, "words": 1000}[pattern]
    seed, ws = 42, []
    for _ in range(n):
        seed = (seed*1103515245 + 12345) % 2147483648
        ws.append(f"w{seed//65536 % p}")
    return ws, f"keys(N, {p}, 42, [])"


SEED = """my less (a: str) (b: str) = a < b
my keys(n: int, bins: int, seed: int, acc: list str): list str =
    if n == 0: acc
    else:
        my s = std::int::mod (seed * 1103515245 + 12345) 2147483648
        my w = "w" + (std::int::mod (std::int::div s 65536) bins).show
        keys(n-1, bins, s, acc + [w])
"""


def task(folder, key, kind):
    pattern, length = key.split("-")
    data, expr = keys(pattern, int(length))
    counts = {}
    for w in data:
        counts[w] = counts.get(w, 0) + 1
    expected = [(k, counts[k]) for k in sorted(counts)]
    if kind == "public":
        code = """my bump t k = std::data::map::insert t k: case std::data::map::get t k:
    opt::nil -> 1
    opt::just c -> c+1
"""
        initial, result = "(std::data::map::empty less)", "std::data::map::to_list t"
    else:
        src = version(Path(os.environ["MAP"]).read_text(), kind)
        code = src[:src.index("my drop_min")] + src[src.index("my visit "):src.index("pub type map")]
        enum, body = code.split("use tree::*")
        code = enum + re.sub(r"\b(empty_node|node)\b", r"tree::\1", body)
        code += """my bump t k = put less t k: case lookup less t k:
    opt::nil -> 1
    opt::just c -> c+1
"""
        initial, result = "tree::empty_node", r"visit t []: \xs p -> xs+[p]"
    code += SEED + f"my ws = {expr.replace('N', length)}\nsay 0\n"
    code += f"my t = ws.fold {initial} bump\nsay 1\nsay: {result}\n"
    path = folder / f"{key}.yu"
    path.write_text(code)
    out = path.with_suffix(".out")
    out.write_text("0\n1\n[" + ", ".join(f"({k}, {c})" for k,c in expected) + "]\n")
    return path, out



if __name__ == "__main__":
    balance.COUNT = 16
    if sys.argv[1] == "--trial":
        sys.path.insert(0, str(D.parent / "2026-12-29-ascending-order"))
        import probe

        def prepare(folder, kind, key):
            root = folder / kind
            root.mkdir(exist_ok=True)
            return task(root, key, kind)

        probe.prepare = prepare
        probe.LOOPS = tuple(sys.argv[3].split(":"))
        probe.CASES = sys.argv[4:]
        os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
        with TemporaryDirectory() as tmp:
            probe.samples(Path(tmp), Path(sys.argv[2]).resolve())
    elif sys.argv[1] == "--inputs":
        for name in sys.argv[4:]:
            task(Path(sys.argv[3]), name, sys.argv[2])
    elif sys.argv[1] == "--source":
        sys.stdout.write(version(Path(sys.argv[3]).read_text(), sys.argv[2]))
    elif len(sys.argv) == 2:
        balance.report(Path(sys.argv[1]))
    else:
        os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
        with TemporaryDirectory() as tmp:
            balance.measure(Path(tmp), list(map(Path, sys.argv[1:3])),
                            [("prepared", key) for key in sys.argv[3:]],
                            lambda folder, key, mode: task(folder, key, "public"))
