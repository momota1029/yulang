"""python3 -B cases.py DEST writes view-*.yu and independent integer answers."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "2026-12-31-tree-folds"))
from trees import emit, fold


def fixed(dest):
    # Keep the tree stable while a tuple captured by the callback changes.
    emit(dest, "view-capture", fold() + r"""
my run t i =
    my weights = (i+1, i*i)
    my mix z v =
        my (a, b) = weights
        z+a*v+b
    walk t 0 mix
my t = build 1 128
say: (0..<96).fold 0: \s i -> s + run t i
""", sum((i+1)*sum(range(1, 128)) + 127*i*i for i in range(96)))

    # A partial walk must leave the unvisited suffix available for later
    # calls. Keep writes up to and including the node making the last send.
    def prefix(i):
        n = 9*(i % 16)
        visited = min(n+1, 127)
        result = n+1 if n < 127 else sum(range(1, 128))
        return result*100000 + visited*(visited+1)//2

    emit(dest, "view-prefix", fold() + r"""
act out:
    our give: int -> int
my take(x: [out] _, n: int) = catch x:
    out::give v, k -> if n == 0: v else: take(k v, n-1)
    ans -> ans
my run t i =
    my $seen = 0
    my visit z v =
        &seen = $seen+v
        z + out::give v
    my limit = 9*std::int::mod i 16
    my a = take(walk t 0 visit, limit)
    a*100000+$seen
my t = build 1 128
say: (0..<160).fold 0: \s i -> s + run t i
""", sum(map(prefix, range(160))))

    # The same child is reached through both edges. Its contribution
    # depends on its position in the traversal and the current callback.
    def shared(i):
        z = i
        for v in [2, 7, 11] * 63 + [2, 7]:
            z = (31*z + i + v) % 1000003
        return z

    emit(dest, "view-shared", fold() + r"""
my base = tree::node(tree::leaf, 2, tree::node(tree::leaf, 7, tree::leaf))
my t = (0..<6).fold base: \a j -> tree::node(a, 11, a)
my run i =
    my mix z v = std::int::mod (31*z+i+v) 1000003
    walk t i mix
say: (0..<64).fold 0: \s i -> s + run i
""", sum(map(shared, range(64))))


def roots(dest):
    # A and B have identical constructor sequences and distinct payloads.
    # Weight the passes differently to catch a swap of the two roots.
    emit(dest, "view-alternate", fold() + r"""
my a = build 1 128
my b = build 201 328
my run i =
    my t = if std::int::mod i 2 == 0: a else: b
    my add z v = z+v
    (i+1)*walk t 0 add
say: (0..<96).fold 0: \s i -> s + run i
""", sum((i+1)*(sum(range(1, 128)) + (i % 2)*200*127) for i in range(96)))

    # Every root is transient. Its middle value changes, but both children
    # remain alive and at the same relative positions.
    emit(dest, "view-replace", fold() + r"""
my a = build 1 64
my b = build 201 264
my run i =
    my t = tree::node(a, i*i, b)
    my add z v = z+v
    walk t 0 add
say: (0..<96).fold 0: \s i -> s + run i
""", sum(sum(range(1, 64)) + i*i + sum(range(201, 264)) for i in range(96)))

    # A one-off walk has no later opportunity to reuse prepared fields.
    emit(dest, "view-single", fold() + r"""
my add z v = z+v*v
my t = build 1 4096
say: walk t 0 add
""", sum(v*v for v in range(1, 4096)))


def shapes(dest):
    # The tuple is wider than the three inline components of the small
    # product. Each field, including the last one, affects the answer.
    emit(dest, "view-wide", r"""
enum chain = empty | link(int, int, int, int, int, chain)
my visit t z f = case t:
    chain::empty -> z
    chain::link(a,b,c,d,e,rest) ->
        my score = a+2*b+3*c+4*d+5*e
        visit(rest, f z score, f)
my t = (1..127).fold chain::empty: \t v -> chain::link(v, v+1, v+2, v+3, v+4, t)
my plus z v = z+v
say: (0..<96).fold 0: \s i -> s + visit t i plus
""", 96*sum(15*v+40 for v in range(1, 128)) + sum(range(96)))

    # Nullary alternatives share no payload. Re-evaluate input every time.
    emit(dest, "view-alternatives", r"""
enum expr = zero | one | input | lit int | add(expr, expr) | sub(expr, expr)
my eval x t = case t:
    expr::zero -> 0
    expr::one -> 1
    expr::input -> x
    expr::lit v -> v
    expr::add(l, r) -> eval x l + eval x r
    expr::sub(l, r) -> eval x l - eval x r
my a = expr::add(expr::input, expr::one)
my b = expr::sub(expr::zero, expr::lit 7)
my t = (0..<5).fold expr::sub(a,b): \t i -> expr::add(t,t)
say: (0..<64).fold 0: \s i -> s + eval i t
""", sum(32*(i+8) for i in range(64)))


def generate(dest):
    fixed(dest)
    roots(dest)
    shapes(dest)


if __name__ == "__main__":
    generate(Path(sys.argv[1]))
