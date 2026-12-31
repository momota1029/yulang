"""Generate small standalone scripts to check each revision's diagnostics and execution."""

import sys
from itertools import product
from pathlib import Path

directory = Path(sys.argv[1])
directory.mkdir(exist_ok=True)


def write(group, n, source):
    (directory / f"{group}{n:04}.yu").write_text(source + "\n")


# Repeated uses, including omitted arguments and both directions of
# numerical widening. Each half of a branch may carry different structure.
seeds = ["7", "3.5", "true", '"a"', "[1]", "(1,2)", "{k: 2,}"]
demands = [
    "x",
    "x/2",
    "x+x",
    "x < 9",
    "x == x",
    "x.0",
    "x.k",
    "x.len",
    "x[0]",
    "x.fold 0 (\\a b -> a+b)",
    "x.map (\\i -> i+1)",
]
for i, (left, right, read) in enumerate(product(seeds, seeds, demands)):
    pre = f"pub pick flag a b = if flag: a else: b\nour use_x x = {read}\n"
    use = f"pick true ({left}) ({right})"
    write("choose", i, pre + f"my x = {use}\nsay: use_x x")
    pre = f"pub pick {{b = {right}}} a = [a,b]\nour use_x x = {read}\n"
    write("mixed", i, pre + f"my xs = pick({left})\nsay: use_x xs[0]")

# A demand can come from a method argument, a negative arrow position,
# or the body of a callback. Include programs with no entry call.
for i, (arg, worker, call) in enumerate(
    product(
        ["1", "3.0", "false", '"b"', "[1,2]", "(3,4)"],
        [
            "x",
            "x+x",
            "x/2",
            "(x+1,x+2)",
            "if flag: x else: x/2",
            "x.1",
            "x.trim",
            "x.map (\\v -> v/2)",
            "x.fold 1 (\\s v -> s+v)",
        ],
        ["f a", "f (f a)", "[a].map f", "[a].fold a (\\z t -> f (z+t))", "f (a/2)"],
    )
):
    source = (
        f"our higher f a = {call}\n"
        f"pub test flag a =\n    my inner x = {worker}\n    higher inner a"
    )
    write("called", i, source + f"\nsay: test true ({arg})\nsay: test false ({arg})")
    write("unused", i, source + "\nsay: 23")

for i, (xs, arg, operation) in enumerate(
    product(
        ["[1,2]", "[1.0,2]", '["a","b"]', "[(1,2),(3,4)]", "[[1],[2]]", "[true,false]"],
        ["0", "[3]", "(1,2)", '"s"', "1.5", "true"],
        [
            "xs+[v]",
            "xs.fold v (\\a t -> a+t)",
            "xs.map (\\t -> (t,v))",
            "xs[0]+v",
            "if b: xs[0] else: v",
            "if b: [v] else: xs",
        ],
    )
):
    write("list", i, f"pub decide b xs v = {operation}\nsay: decide true {xs} ({arg})")

# Repeated reads in different layouts and lexical scopes.
for i, (body, x, y) in enumerate(
    product(
        [
            "x+1",
            "(x,x)",
            "x/2",
            "if x < 3: x else: x+1",
            "x.len",
            "(x.0+x.1,x.1)",
            "x.map (\\i -> (i,i/2))",
            "x.fold 0 (\\a b -> a+b)",
        ],
        seeds,
        seeds,
    )
):
    write(
        "repeat",
        i,
        f"pub first x = {body}\nmy a = {x}\nmy b = {y}\n"
        "say: first a\nsay: first b\nsay: first a",
    )

# Source-level aliases, including two equal arguments, privately computed
# products and calls with a different tag or product shape later on.
for i, (body, last) in enumerate(
    product(
        [
            "(x.0+1,x.1*2)",
            "(x.1,x.0+x.1)",
            "(x.1/2, x.0+x.1)",
            "\n    my t = x.0-x.1\n    ((t,t),x.0+t)",
            "\n    my t = x.1+1\n    my y = t*x.0\n    if t < 7: (t,y) else: (y,t)",
            '\n    if x.0 < 0: builtin::abort "underflow"\n    (x.0*x.1,x.0+x.1)',
            "(a+x.0,x.1)",
            "(x.0, (x.1, x))",
            "(x.0 < x.1,x.0 == x.1)",
            "(x.1 > 2, if x.0 < 0: x.1 else: x.0)",
        ],
        ["(b,b)", "(b,a)", "(a-b,a+b)", "(d,d)", "(a,d)", "(true,2)", "a", "(a,b,a)"],
    )
):
    write(
        "relocate",
        i,
        f"my a = 1+1\nmy b = 2+3\nmy d = 1.0+0.5\npub f x = {body}\n"
        f"say: (f (a,a),f (a,b),f (b,a),f {last})",
    )

# The receiver can also be a tuple field, a companion, a nominal, an
# alias with an offered field, or open in an uncalled declaration.
for i, (actual, body, seed, used) in enumerate(
    product(
        [
            "[1,2,3]",
            "[true,false]",
            "[[1],[2]]",
            "[(1,2),(3,4)]",
            "[]",
            "(0..<4)",
            '"ab"',
            '"a\\nb".lines',
            "1",
            "{fold: \\a f -> f a 3,}",
            "{index: \\k -> k+1,}",
            "one {fold: 2,index: 3}",
        ],
        [
            "xs.fold y (\\s x -> s+x)",
            "xs.fold y (\\s x -> (x,s))",
            "xs.fold y (\\s x -> s)",
            "xs[0]",
            "xs[y]",
            "(xs[0],xs.fold y (\\s x -> s+x))",
            "xs.fold (xs[0]) (\\s x -> s+x)",
            "if b: xs[0] else: y",
            "xs.map (\\x -> x+y)",
            "xs.map (\\x -> x).fold y (\\s x -> s+x)",
        ],
        ["0", "false", "(1,2)"],
        [False, True],
    )
):
    src = "struct one {fold:int,index:int}\n" if actual.startswith("one ") else ""
    src += "pub probe b xs =\n" if used else f"pub probe b =\n    my xs = {actual}\n"
    src += f"    my y = {seed}\n    {body}\n"
    if used:
        src += f"my data = {actual}\n"
    write("receiver", i, src + ("say: probe true data" if used else "say: 1"))

# Negative occurrences, field views and the distinction between
# interpreted array literals and a real list producer.
for i, (arg, lower, head, result, called) in enumerate(
    product(
        ["x", "(x:array int)", "(x:list int)"],
        ["[]", "[2,3]", "x", "x+[3]", "x.map (\\i -> i+1)"],
        ["x", "id x", "wrap x (\\u -> u)", "if b: [2] else: x"],
        ["v", "v[0]", "as_array v", "as_list v", "(v,as_array v)"],
        [False, True],
    )
):
    source = (
        "my id a = a\nmy wrap a f = f a\n"
        "my as_array (xs:array int) = xs\nmy as_list (xs:list int) = xs\n"
        f"pub pick b {arg} =\n    my v = if b: {head} else: {lower}\n    {result}\n"
    )
    write("container", i, source + ("say: pick true [1,2]" if called else "say: 1"))

for i, (decl, replacement, update, consume) in enumerate(
    product(
        ["", ":array int", ":list int", ":array float", ":list bool"],
        ["$xs", "[$xs[0],3]", "[3.0]", "$xs+[1]", "[true]"],
        ["&xs = y", "&xs[0] = y[0]", "say: y[0]"],
        ["$xs", "as_array $xs", "as_list $xs", "($xs[0],y[0])"],
    )
):
    source = (
        "my as_array (xs:array int) = xs\nmy as_list (xs:list int) = xs\n"
        f"my $xs{decl} = [1,2]\nmy y = {replacement}\n{update}\nsay: {consume}"
    )
    write("mutated", i, source)

# Source reports sent from execution-system tests. Preserve even a
# rejected program's distinction between a diagnostic and a VM limit.
write(
    "external",
    0,
    "struct pair {lo: int, hi: int}\nmy p = pair {lo: 1, hi: 2}\nsay: ([p], 0, p)",
)
write(
    "external",
    1,
    "my xs = (0..<131).map: \\i -> (i,i+1)\n"
    "my ys = xs.map: \\(x,y) -> (x,(0..<2))\nmy (a,b) = ys[0]\nsay: b",
)

# An index may select a splice even if the RHS looks scalar. Vary the
# site contributing the range and check initializers independently of
# whether the function will be called.
for i, (start, key, value, second, call) in enumerate(
    product(
        ["[1,2]", "[1.0,2]", "[true,false]", '["a","b"]', '"abc"', "[(1,2),(3,4)]"],
        ["0", "by id 0", "0..<1", "id (0..<1)"],
        ["3", 'id "q"', "false", "(2,3)", "id ($xs[0])", "if b: 4 else: 0.5"],
        [
            "&xs[k] = v",
            "&xs[k] += v",
            "&xs[0] = v\n    &xs[k] = v",
            "&xs[k] = v\n    &xs[0..<1] = v",
        ],
        [False, True],
    )
):
    source = (
        "my id x = x\nmy by f x = f x\n"
        f"pub assign b =\n    my $xs = {start}\n    my k = {key}\n"
        f"    my v = {value}\n    {second}\n    $xs\n"
    )
    write("write", i, source + ("say: assign true" if call else "say: 0"))


# Open the same branch at multiple result types, including a failed
# annotation behind an invalid subject. Leave unreachable bodies intact.
for i, (left, right, arms) in enumerate(
    product(
        ["true", "1", "[1,2]", "(1,false)", "[]", "undefined_value"],
        ["false", "2.5", "[false]", "(true,1)", "[]", '"s"'],
        [
            "true -> 1\n    false -> 2",
            "_ -> x",
            "a -> (a,x)",
            "(a: int) -> a",
            "(a: impossible_type) -> a",
            "(a,b) -> (b,a)",
            "[] -> x\n    [a,..r] -> r",
            "[] -> 1\n    [a,..r] -> a",
            "true -> x",
        ],
    )
):
    source = (
        f"pub choose x = case x:\n    {arms}\n"
        f"say: choose ({left})\nsay: choose ({right})\nsay: choose ({left})"
    )
    write("xcase", i, source)


for i, (expr, operation, arm, value) in enumerate(
    product(
        ["ask::read x", "ask::read 4 + x", "x", "ask::read (ask::read x)"],
        ["ask::read y", "ask::unknown y"],
        ["k y", "k (y+1)", "k (y+2) + k (y+3)", "k false", "x+y", "y"],
        ["1", "2.0", '"s"', "true"],
    )
):
    source = (
        "act ask:\n    our read: int -> int\n"
        f"my f x = (catch ({expr}):\n    {operation}, k -> {arm}\n    n -> n)\n"
        f"say: f 2\nsay: f ({value})\nsay: f 5"
    )
    write("xcatch", i, source)


for i, (outer, inner, before, body) in enumerate(
    product(
        ["1..2", "[1,2]", "0..<2"],
        ["1..3", "[2,1]", "[..(1..3)]"],
        [
            "if $n == 1: redo",
            "if j == 2: next",
            "if i == 2: last",
            "if j == 1: say i",
        ],
        ["say (i,j)", "say $n", "&n = $n + i + j", "say (j+false)"],
    )
):
    source = (
        f"my $n = 0\nfor i in {outer}:\n    for j in {inner}:\n"
        f"        &n = $n + 1\n        {before}\n        {body}\n"
        "for k in 1..2:\n    if k == 2: next\n    say k\nsay $n"
    )
    write("xloop", i, source)
