"""Cross checked and failed selections with independent fields and other consumers."""
import itertools
from pathlib import Path
import sys

out = Path(sys.argv[1])
out.mkdir(exist_ok=True)
header = """struct sample {scores:list int, bias:int}
my id x = x
"""
for i, (target, key, other, swap) in enumerate(itertools.product(
    ["m.scores", "(id m.scores)", "(id [4,5])", "({index:(\\j -> j+2),})", "m.bias"],
    ["0", "1", "true"],
    ["m.bias", "m.scores[0]", "m.scores[false]", "(m.bias,m.bias)", "m.no_such"],
    [False, True],
)):
    pair = [f"{target}[{key}]", other]
    if swap:
        pair.reverse()
    (out / f"bracket{i:03}.yu").write_text(header + f"""pub read (m:sample) = ({', '.join(pair)})
say: read (sample {{scores:[3,7],bias:5}})
""")

for i, (source, start, body, prefix) in enumerate(itertools.product(
    ["(0..<n)", "[n,2]", "(id [n,3])"],
    ["0", "false"],
    ["s+x", "id (s+x)", "s+true", "(x,s)", "x==n", "s"],
    ["", "my $c = n\n    ", "my f v = v+1\n    "],
)):
    (out / f"replay{i:03}.yu").write_text(f"""my id x = x
pub go n =
    {prefix}{source}.fold {start} (\\s x -> {body})
say: go 2
""")

for i, (target, other, swap) in enumerate(itertools.product(
    ["m.scores[true]", "m.scores[0]", "xs[0]", "xs[true]"],
    ["1+true", "(1 0)", "(if true:1 else:(1,2))", "false.sqrt", "true+false"],
    [False, True],
)):
    pair = [target, other]
    if swap:
        pair.reverse()
    (out / f"priority{i:03}.yu").write_text(header + f"""pub f (m:sample) xs = ({', '.join(pair)})
say: f (sample {{scores:[3,7],bias:5}}) [1,2]
""")

for i, val in enumerate(["[2]", "{index:(\\_ -> 7),}", "1"]):
    (out / f"generic{i:03}.yu").write_text(f"""pub f xs i = (xs[i], i)
say: f {val} 0
""")

# A failed trial can follow a projection which has just recorded an
# invalid member. Swap their order and include unused public bodies.
for i, (target, step, other, invoke) in enumerate(itertools.product(
    ["(0..<n)", "(id [n,3])"],
    ["if id x:s else:1", "(id x) true", "id (s+x)"],
    ["{}", "(true.no_such_member, {})", "({}, true.no_such_member)", "({}, n)"],
    ["say: go 2", "say: 7"],
)):
    fold = f"{target}.fold 0 (\\s x -> {step})"
    (out / f"sibling{i:03}.yu").write_text(f"""my id x = x
pub go n = {other.format(fold)}
{invoke}
""")
