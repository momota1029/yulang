"""Generate inputs and independent answers."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / '2026-12-31-tree-folds'))
from trees import emit

folder = Path(sys.argv[1]) / "cases"
request = """act ask:
    our get: int -> int
my answer(body:[ask] _) = catch body:
    ask::get i, k -> answer (k (i+1))
    ans -> ans
my read i = ask::get i
"""


def run(limit, ann="f", call="f i"):
    # A stride of two keeps these examples outside the unit-step SSA path.
    return f"""my run {ann} i s =
    if i < {limit}: run f (i+2) (s+{call})
    else: s
"""


for n in [64, 256, 1024]:
    limit = 2*n
    total = sum(i+1 for i in range(0, limit, 2))
    emit(folder, f"step-{n}", run(limit) + """my bump i = i+1
say: run bump 0 0""", total)
    emit(folder, f"pair-{n}", f"""my plus a x = a+x
my run i f g s =
    if i < {limit}: run(i+2, f, g, s + f i + 2 * g i)
    else: s
say: run(0, plus 1, plus 2, 0)""", sum(3*i+5 for i in range(0, limit, 2)))
    emit(folder, f"repay-{n}", "my bump x = x+1\n" + run(limit, call="(f bump) i") +
         "my same x = x\nsay: run same 0 0", total)
    emit(folder, f"request-{n}", request + run(limit) + "say: answer: run read 0 0", total)

for name, row in [("visible", "ask"), ("open", "_")]:
    emit(folder, name, request + run(2048, f"(f:int -> [{row}] int)") +
         "say: answer: run read 0 0", 1024**2)

emit(folder, "unit", """my run f i n s = if i < n: run f (i+1) n (s+f i) else: s
my real (x: float) = x
say: run real 0 8192 0.5""", sum(range(8192)) + 0.5)

emit(folder, "mixed", request + """my go(n:int, f:int -> [ask] int, g) =
    if n == 0:
        catch (f 1 * 100 + g 2):
            ask::get i, k -> k 30
    else: go(n-1, f, g)
say: answer: go 256 read read""", 3003)

emit(folder, "shots", r"""act ask:
    our get: () -> int
my save h = catch ask::get() + h 0:
    ask::get(), k -> k
    v -> \_ -> v
my fire n f i =
    if n == 0: catch f i: ask::get(), k -> k 1000
    else: fire(n-1, f, i)
my saved = save: \x -> ask::get() * 100
my run i = catch fire 128 saved i: ask::get(), k -> k 5
say: (0..<32).fold 0: \s i -> s + run i""", sum(500+i for i in range(32)))
