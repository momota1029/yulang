"""Generate recursive Yuami programs and independent scalar answers.

Run python3 trees.py ROOT. The trees/ inputs build once and traverse repeatedly.
The small/ inputs exercise boundaries and fallback behavior.
"""

from pathlib import Path
import sys


def emit(dest, name, program, result):
    dest.mkdir(parents=True, exist_ok=True)
    (dest / (name + ".yu")).write_text(program.strip() + "\n", encoding="utf-8")
    (dest / (name + ".out")).write_text(f"{result}\n", encoding="utf-8")


BST = """enum tree = leaf | node(tree, int, tree)
my build(lo: int, hi: int): tree =
    if hi <= lo: tree::leaf
    else:
        my mid = std::int::div (lo+hi) 2
        tree::node(build(lo, mid), mid, build(mid+1, hi))
"""


def fold(reverse=False):
    first, last = ("r", "l") if reverse else ("l", "r")
    return BST + f"""my walk t z f = case t:
    tree::leaf -> z
    tree::node(l, v, r) ->
        my a = walk {first} z f
        my b = f a v
        walk {last} b f
"""


def timed(dest):
    for reverse, name in [(False, "inorder"), (True, "reverse")]:
        keys = range(2047, 0, -1) if reverse else range(1, 2048)
        result = 0
        for seed in range(6):
            z = seed
            for k in keys:
                z = (31*z + k) % 1000003
            result += z
        emit(dest, name, fold(reverse) + r"""
my mix z v = std::int::mod (z*31+v) 1000003
my t = build 1 2048
say: (0..<6).fold 0: \s seed -> s + walk t seed mix
""", result)

    # Rebuild the closure at each pass. Its captured threshold changes.
    emit(dest, "captured", fold() + r"""
my above t k =
    my visit z v = if v > k: z+v else: z
    walk t 0 visit
my t = build 1 2048
say: (0..<6).fold 0: \s i -> s + above(t, 350*i)
""", sum(sum(range(350*i+1, 2048)) for i in range(6)))

    emit(dest, "chain", CHAIN + r"""
my step z v = z + v*v
my xs = (1..2047).fold chain::empty: \t i -> chain::link(i, t)
say: (0..<6).fold 0: \s i -> s + visit xs i step
""", 6*sum(i*i for i in range(1, 2048)) + sum(range(6)))

    emit(dest, "leaves", LEAVES + r"""
my grow(i: int, n: int): binary =
    if n == 1: binary::tip i
    else:
        my half = std::int::div n 2
        binary::fork(grow(i, half), grow(i+half, half))
my weight v = v*v + 3
my t = grow 1 1024
say: (0..<8).fold 0: \s i -> s + total t weight
""", 8*sum(i*i + 3 for i in range(1, 1025)))

    # Evaluate the same expression for eight values of the free variable.
    # Recover the coefficients bottom-up, with no recursive evaluator.
    layer = [(0, 1) if i % 11 == 0 else (i, 0) for i in range(1, 1025)]
    stride = 1
    while len(layer) > 1:
        pairs = zip(layer[::2], layer[1::2])
        layer = [(a + sign*c, b + sign*d)
                 for j, ((a, b), (c, d)) in enumerate(pairs)
                 for sign in [-1 if (1 + 2*j*stride) % 3 == 0 else 1]]
        stride *= 2
    a, b = layer[0]
    assert b != 0
    emit(dest, "expr", EXPR + r"""
my grow(i: int, n: int): expr =
    if n == 1:
        if std::int::mod i 11 == 0: expr::input else: expr::lit i
    else:
        my half = std::int::div n 2
        my a = grow i half
        my b = grow(i+half, half)
        if std::int::mod i 3 == 0: expr::sub(a,b) else: expr::add(a,b)
my t = grow 1 1024
say: (1..8).fold 0: \s x -> s + eval x t
""", 8*a + sum(range(1, 9))*b)


CHAIN = """enum chain = empty | link(int, chain)
my visit t z f = case t:
    chain::empty -> z
    chain::link(v, rest) -> visit(rest, f z v, f)
"""

LEAVES = """enum binary = tip int | fork(binary, binary)
my total t f = case t:
    binary::tip v -> f v
    binary::fork(l, r) -> total l f + total r f
"""

EXPR = """enum expr = lit int | input | add(expr, expr) | sub(expr, expr)
my eval x t = case t:
    expr::lit v -> v
    expr::input -> x
    expr::add(l, r) -> eval x l + eval x r
    expr::sub(l, r) -> eval x l - eval x r
"""


def small(dest):
    # The fingerprint changes if the visit order changes or a prefix replays.
    def digits(items):
        z = 0
        for value in items:
            z = 10*z + value
        return z

    emit(dest, "state", fold() + """
my run t =
    my $seen = 0
    my record z v =
        &seen = $seen*10+v
        z+v
    my sum = walk t 0 record
    $seen*100+sum
say: run: build 1 9
""", digits(range(1, 9))*100 + sum(range(1, 9)))

    emit(dest, "multishot", fold() + """
act flip:
    our coin: () -> bool
my paths(action: [flip] _) = catch action:
    flip::coin(), k -> paths(k true) + paths(k false)
    v -> v
my choose z v =
    if std::int::mod v 3 == 2:
        if flip::coin(): z*10+v else: z*10+9
    else: z*10+v
my t = build 1 8
say: paths: walk t 0 choose
""", sum(digits([1, a, 3, 4, b, 6, 7]) for a in (2, 9) for b in (5, 9)))

    emit(dest, "stop", fold() + """
act endwalk:
    our stop: int -> never
my first(action: [endwalk] _) = catch action:
    endwalk::stop v, _ -> v
    v -> v
my until z v = if v == 5: endwalk::stop z else: z*10+v
my t = build 1 10
say: first: walk t 0 until
""", digits(range(1, 5)))

    swapped = fold().replace("f a v", "f v a")
    emit(dest, "swapped", swapped + """
my put v z = z*10+v
my t = build 1 10
say: walk t 0 put
""", digits(range(1, 10)))

    emit(dest, "partial", fold(True) + """
my scaled factor z v = z*10+factor*v
my t = build 1 5
say: walk(t, 0, scaled 2)
""", digits(range(8, 0, -2)))

    emit(dest, "empty", fold() + """
my skip z v = std::int::div z 0
say: walk tree::leaf 91 skip
""", 91)

    emit(dest, "overflow", fold() + """
my put z v = z*10+v
my t = build 1 24
say: walk t 0 put
""", digits(range(1, 24)))

    # Build iteratively so a small --depth budget fails in the traversal.
    emit(dest, "depth", fold() + r"""
my put z v = z+v
my t = (1..127).fold tree::leaf: \l i -> tree::node(l, i, tree::leaf)
say: walk t 0 put
""", sum(range(1, 128)))

    emit(dest, "shared", LEAVES + """
my score v = v*v
my a = binary::fork(binary::tip 3, binary::tip 5)
my b = binary::fork(a, a)
say: total(binary::fork(b, a), score)
""", 3*(3**2 + 5**2))

    emit(dest, "branch_overflow", LEAVES + """
my weight v = 3000000000000000000*v
my t = binary::fork(binary::tip 2, binary::tip 3)
say: total t weight
""", 3*10**18*(2+3))

    emit(dest, "chain_post", CHAIN + r"""
my post t f = case t:
    chain::empty -> 0
    chain::link(v, rest) -> f(post rest f, v)
my put z v = z*10 + v
my xs = (1..9).fold chain::empty: \t i -> chain::link(i, t)
say: post xs put
""", digits(range(1, 10)))

    emit(dest, "env", EXPR + """
my a = expr::sub(expr::lit 8, expr::input)
my b = expr::add(expr::input, expr::lit 4)
my t = expr::sub(a, b)
say: eval 9 t * 100 + eval 2 t
""", (4 - 2*9)*100 + (4 - 2*2))


if __name__ == "__main__":
    root = Path(sys.argv[1])
    timed(root / "trees")
    small(root / "small")
