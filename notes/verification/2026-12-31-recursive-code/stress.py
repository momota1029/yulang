"""python3 -B stress.py DEST adds hot-*.yu and integer .out answers to DEST."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "2026-12-31-recursive-callbacks"))
from cases import OUT, TOTAL, series
from trees import CHAIN, LEAVES, emit, fold

N = 127
PASSES = 160
KEYS = range(1, N+1)
LATE = PASSES-2


def handled(dest):
    example = series(dest, "hot-", N, PASSES, OUT)

    # First vary only scalar inputs. On the penultimate pass overflow
    # after most of the sends. The final pass fits a signed word again.
    def late(i):
        z = i
        for v in KEYS:
            if i == LATE and v == N-1:
                z *= 2**60
            z += v+i+v-1
        return z+i+N+3*(i+sum(KEYS))

    example("late", TOTAL + f"""my run t i =
    my scale = if i == {LATE}: {2**60} else: 1
    my $seen = i
    my visit z v =
        &seen = $seen+v
        my a = if v == {N-1}: z*scale else: z
        a + out::give v
    my answer = total(walk t i visit, i)
    answer+3*$seen
""", late)

    # Here only the handler's next state overflows. The reply always fits.
    seed = 2**63-N+3
    example("seed", f"""my count(x: [out] _, s: int) = catch x:
    out::give v, k -> count(k v, s+1)
    ans -> ans+s
my run t i =
    my first = if i == {LATE}: {seed} else: i
    my $seen = i
    my add z v =
        &seen = $seen+1
        z + out::give v
    my a = count(walk t i add, first)
    a + 7*$seen
""", lambda i: i+sum(KEYS)+(seed if i == LATE else i)+N+7*(i+N))

    # On a cut, keep the write before the request and omit the one after.
    def cut(i):
        seen = i
        z = 0
        for v in KEYS:
            seen += v
            s = i+v-1
            if s > PASSES:
                return (v+s)*100000+seen
            seen += 10
            z += v+s
        return (z+i+N)*100000+seen

    example("cut", f"""my count(x: [out] _, s: int) = catch x:
    out::give v, k -> if s > {PASSES}: v+s else: count(k (v+s), s+1)
    ans -> ans+s
my run t i =
    my $seen = i
    my visit z v =
        &seen = $seen+v
        my r = out::give v
        &seen = $seen+10
        z+r
    my a = count(walk t 0 visit, i)
    a*100000+$seen
""", cut)

    # An arm that does not bind a continuation must see the prefix too.
    example("abort", f"""my first(x: [out] _, s: int) = catch x:
    out::give v, _ -> v+s
    ans -> ans+s
my run t i =
    my $seen = i
    my at = {N} - std::int::mod i 3
    my visit z v =
        &seen = $seen+v
        if v == at: out::give z else: z+v
    my a = first(walk t 0 visit, i)
    a*100000+$seen
""", lambda i: (sum(range(1, N-i%3))+i)*100000 + i+sum(range(1, N-i%3+1)))

    # A second request uses the response to the first request but must
    # see a *different* handler state.
    def twice(i):
        z = i
        for v in KEYS:
            s = i+2*(v-1)
            a = v+i+s
            b = a+v+s+1
            z += a+3*b
        return z+i+2*N

    example("twice", TOTAL + """my run t i =
    my visit z v =
        my a = out::give (v+i)
        my b = out::give (a+v)
        z+a+3*b
    total(walk t i visit, i)
""", twice)


def values(dest):
    example = series(dest, "hot-", N, PASSES)

    def aliases(i):
        left, right, z = i, 2*i, 0
        for v in KEYS:
            left += v
            right += left
            z += left+v + right-v
        return z+3*left+7*right

    example("alias", """my run t i =
    my $a = i
    my $b = 2*i
    my read n = $a+n
    my other n = $b - n
    my visit z v =
        &a = $a+v
        &b = $b+$a
        z + read v + other v
    my x = walk t 0 visit
    x+3*$a+7*$b
""", aliases)

    # Use binary fractions so the answer is independent of formatting.
    example("float", f"""my run t i =
    my weight = 0.25+0.5*i
    my visit z v = z+weight*v
    my a = walk t 0.0 visit
    if a*4.0 == (1.0+2.0*i)*{sum(KEYS)}: 1 else: 0
""", lambda i: 1)

    def remainder(i):
        z = i
        for v in KEYS:
            z = (31*z+v+i) % (99991+i)
        return z

    example("divisor", """my run t i =
    my divisor = 99991+i
    my mix z v = std::int::mod (31*z+v+i) divisor
    walk t i mix
""", remainder)

    both = series(dest, "hot-", N, 2*PASSES)
    both("switch", """my plus k z v = z+k*v
my minus k z v = z - k*v
my run t i =
    my visit = if std::int::mod i 2 == 0: plus i else: minus i
    walk t i visit
""", lambda i: i+(-1 if i%2 else 1)*i*sum(KEYS))


def frames(dest):
    # Same code and values, different number of suspended parent visits.
    emit(dest, "hot-spine", fold() + rf"""
my add z v = z+v
my a = build 1 {N+1}
my b = (1..{N}).fold tree::leaf: \t v -> tree::node(t, v, tree::leaf)
my run i =
    my t = if i == {LATE}: b else: a
    walk t i add
say: (0..<{PASSES}).fold 0: \s i -> s + run i
""", PASSES*sum(KEYS)+sum(range(PASSES)))

    # Tail assignment swaps two accumulators at each link.
    def turn(i):
        a, b = i, 2*i
        for v in reversed(KEYS):
            a, b = b, a+v
        return 3*a+b

    emit(dest, "hot-swap", CHAIN + rf"""
my turn t a b f = case t:
    chain::empty -> 3*a+b
    chain::link(v, rest) -> turn(rest, b, f a v, f)
my plus z v = z+v
my xs = (1..{N}).fold chain::empty: \t v -> chain::link(v, t)
say: (0..<{PASSES}).fold 0: \s i -> s + turn xs i (2*i) plus
""", sum(turn(i) for i in range(PASSES)))

    # Two distinct non-tail return sites. Reuse the exact same subtrees.
    emit(dest, "hot-shared", LEAVES + rf"""
my base = binary::fork(binary::tip 3, binary::tip 5)
my t = (0..<6).fold base: \a i -> binary::fork(a,a)
my run i =
    my weight v = i+v*v
    total t weight
say: (0..<{PASSES}).fold 0: \s i -> s + run i
""", 64*sum(2*i+3**2+5**2 for i in range(PASSES)))


def generate(dest):
    handled(dest)
    values(dest)
    frames(dest)


if __name__ == "__main__":
    generate(Path(sys.argv[1]))
