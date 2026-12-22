"""Reproduce declaration, CLI and dispatch comparisons from the repository root."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import re
import subprocess

import libraries


def small_controls(folder):
    def select(source, names):
        blocks = re.split(r"(?=^(?:our|my|pub) )", Path(source).read_text(), flags=re.M)
        return "".join(
            part for part in blocks
            if (m := re.match(r"^(?:our|my|pub) (\w+)", part)) and m[1] in names
        )

    base = select("lib/std/stats/numeric.yu", {"finite", "magnitude", "check_values"})
    base += select("lib/std/stats.yu", {"sample_size", "accumulate", "compensated", "reduced", "mean"})
    role = """pub role Statistics 'xs:
    pub xs.mean = mean xs
impl Statistics 'xs
"""
    module = "mod column:\n" + "".join("    " + line + "\n" for line in base.splitlines())
    method = "say: [2,3,4].mean\n"
    (folder / "06.yu").write_text(base + "say: mean [2,3,4]\n")
    (folder / "07.yu").write_text(base + role + method)
    (folder / "08.yu").write_text(module + "use column::*\n" + role + method)
    (folder / "09.yu").write_text("use std::stats::methods::*\nsay: 2.0 + 2.0\n")


def generate(root):
    small_controls(root / "inputs/small")
    libraries.generate(root / "user")
    folder = root / "roots"
    folder.mkdir()
    origin = """mod origin:
    pub seed = {say "seed"; 2+3}
    pub square x = x*x
    pub pair = (seed, seed+1)
    pub alias = square
"""
    consumer = """mod consumer:
    use origin::*
    pub least(xs: list float) = xs.fold xs[0] (\\a x -> if x<a: x else: a)
"""
    bodies = [
        "x+origin::seed", "x+seed", "origin::alias x", "alias x",
        "(origin::pair).0", "pair.1", "(if x == 0: seed else: right (x-1))",
        "(if x == 0: pair.0 else: right (x-1))",
        "if x==0: origin::seed else: left (x-1)", "(\\ y -> origin::seed + y) x",
        "x+offset", "x+origin::square seed",
    ]
    for i, (body, early, bad, swapped) in enumerate(
        product(bodies, (True, False), (False, True), (False, True))
    ):
        functions = f"    pub left (x:int):int = {body}\n    pub right x = left x\n"
        if bad:
            functions += "    my unused (x:int):int=origin::pair\n"
        offset = '    my offset = {say "offset"; seed+2}\n'
        module = consumer + (functions + offset if early else offset + functions)
        program = (module + origin if swapped else origin + module) + "say: consumer::right 3\n"
        (folder / f"m{i:03d}.yu").write_text(program)
    for i, expr in enumerate(["meter::seed", "seed", "meter::item", "item"]):
        for j, right in enumerate(["self.left (k-1)", "self.value", "get (k-1)"]):
            (folder / f"s{i}_{j}.yu").write_text(f"""mod meter:
    pub seed = {{say "init"; 5+2}}
    pub item = (seed,2)
use meter::*
struct boxx {{ value:int }} with:
    our self.left k = if k == 0: {expr} else: self.right (k-1)
    our self.right k = if k == 0: 21 else: {right}
our get k = (boxx {{value:1}}).left k
say: get 3
""")
    folder = root / "adversary"
    folder.mkdir()
    for i, program in enumerate(boundaries()):
        (folder / f"{i:03d}.yu").write_text(program + "\n")


def boundaries():
    methods = "use std::stats::methods::*\n"
    functions = "use std::stats::*\n"
    both = methods + functions
    return [
        methods + 'say: [0,1,3].mean',
        functions + 'say: mean [1,2,3]',
        both + 'say: mean [10,20]',
        both + 'say: (mean [1,3],[10,20].mean)',
        methods + 'say: mean [1,2]',
        functions + 'say: [1,2].mean',
        methods + 'say: [1,2].mean\nsay: [1,2].mean',
        methods + 'say: (1,2).mean',
        methods + 'say: 7',
        methods + 'my x = []\nsay: x.mean',
        methods + 'say: [].mean',
        methods + 'say: [true,false].mean',
        methods + 'say: [2.5,-3,1].mean',
        methods + 'say: [0,1,2].median',
        methods + 'say: [1,2,3].observations',
        methods + 'say: [1,2,3].describe.mean',
        methods + 'say: 7\nsay: [].mean\nsay: 9',
        methods + 'say: 23\nmy unused x = x+missing\nsay: 44',
        methods + 'my mean x = 5\nsay: ([1,3].mean,mean false)',
        functions + 'my mean x = 2\nsay: mean true',
        methods + 'my finite x = false\nmy compensated xs = -5.0\nsay: [2,4].mean',
        methods + 'my x = {mean:11,}\nsay: x.mean',
        methods + 'my x = {mean:[1,3],}\nsay: x.mean.mean',
        both + 'our f x = x.mean\nsay: f [10,2]',
        methods + 'my f x = x.mean\nsay: f [0.0,0.5]',
        methods + 'my f xs = xs.mean\nmy g xs = xs.median\nsay (f [3,1,4],g [4,6,2])',
        methods + 'my xs = {say 1; [2,3,4]}\nsay: xs.mean',
        methods + 'my xs = {say 1; [2,3,4]}\nsay: xs.nope',
        methods + 'my l = [1,2,3]\nmy m = l.mean\nsay: m',
        methods + 'my each f = f [2,4]\nmy read x = x.mean\nsay: each read',
        functions + 'my f = mean\nsay: f [1,3]',
        functions + 'my f = median\nsay: f [2,5]',
        functions + 'my f = mean\nsay: false',
        functions + 'my f = mean\nmy g = f\nsay: g [1,2]',
        functions + 'my f x = x\nsay: f mean [1,3]',
        methods + 'say: true\nmy f = unknown\nsay: [1,2].mean',
        functions + 'say: mean',
        functions + 'say: sorted []',
        functions + 'say: [] | mean',
        methods + 'our f () = (if true: [1,4] else: [8,9]).mean\nsay: f()',
        methods + 'our f xs = if true: xs.mean else: 5.0\nsay: f [1,2]',
        methods + 'our f x = 2\nour f x = 4\nsay: [1,2].mean',
        methods + 'our f x = [\n',
        methods + 'say: args::get()',
        methods + 'say: 1.0e999\nsay: [1,2].mean',
        'use std::stats::{*,mean as avg}\nmy mean x = 0\nsay (avg [1,3],mean 4)',
        'use std::stats::{*,median as mid}\nsay (mid [1,2],median [3,2])',
        'use std::stats::{*,median as mid}\nmy mid x = x\nsay: 1',
        'use std::stats::{*,unknown}\nsay: 1',
        'use std::stats::{*,missing as mean}\nsay: 1',
        'use std::stats::methods::{*, mean}\nsay: 1',
        'use std::stats::methods::{*,observations as raw}\nsay (raw [2,4],[1,3].mean)',
        methods + 'use std::stats::methods::*\nsay: [1,9].mean',
        methods + 'struct foo {n:int} with:\n    our x.mean = x.n+2\nsay: (foo {n:1}).mean',
        methods + 'struct sensor {readings:list int} with:\n    impl Observations:\n        pub s.nobs = builtin::length s.readings\n        pub s.observation i = s.readings[i]*1.0\nsay: (sensor {readings:[1,2]}).observations',
        methods + 'struct point {value:int}\nsay: (point {value:1}).mean',
        methods + 'struct distance_space {n:int}\nsay: [1,3].mean',
        methods + "pub role Statistics 't:\n    pub t.a = 1\nsay: 3",
        methods + "pub role Stats2 't:\n    pub t.mean = 1\nimpl Stats2 't\nsay: 3",
        methods + "pub role New 't:\n    pub t.mean: int\nsay 42",
        methods + 'our x.mean = 4\nsay: [1,2].mean',
        methods + 'use std::stats::dist::*\nsay: dnorm 0 1 0.5',
        methods + 'mod local:\n    pub x = [2,3]\nsay: local::x.mean',
        methods + 'mod std:\n    pub mod stats:\n        pub mod methods:\n            pub x = 12\nsay: x',
        'use std::stats::table::*\nmy parse = delimited\nour opaque f n = n+1\nsay: opaque parse 8',
        'use std::stats::table::*\nsay: delimited "," "a,b\\n1,2\\n"',
        'use std::stats::dist::*\nsay: qnorm 0 1 0.5',
        'use std::stats::order::*\nuse std::stats::*\nsay: median [3,2]',
        methods + 'say: [1,2].mean\nmy bad x = 1+false',
        methods + 'say: [1,2].mean\nmy bogus y = [1,2].zzzzz',
        methods + 'say: [1,2].mean\nmy bad (x: bad) = x',
        methods + 'say: "α"\nsay: (1+false)',
        methods + 'say: "早い"\nsay: [1,2].mean',
        methods + 'my x = [2,3]\nsay: x.fold 0 (\\n x -> n+x)\nsay: x.mean',
        functions + 'say: mean [0.0, -1.0e308, 1.0e308]',
        methods + 'say: [1,3].quantile 2',
        methods + 'say: [1,3].quantile 0.5',
        methods + 'say: [1,2].mean + [2,4].mean',
        methods + 'my _ = [1,2].mean\nsay: 3',
        methods + 'say: [0.0/0.0].mean',
        methods + 'say: [1.0/0.0].mean',
        methods + 'say: [1,2].stream_summary.mean',
        methods + 'say: (0..<5).list.mean',
        methods + 'say: [1,2].mean\nmy $a = 1\n&a = $a+1\nsay: $a',
        methods + 'say: [3,4].mean\nbuiltin::abort "end"',
        functions + 'pub use mean as avg\nsay: avg [1,3]',
    ]


def examples():
    for pattern in (
        "examples/[0-9]*.yu",
        "examples/playground/*.yu",
        "examples/effect-hygiene/*.yu",
        "tools/continuations/cps/examples/*.yu",
        "tools/continuations/cps/workloads/*.yu",
    ):
        yield from sorted(Path().glob(pattern))


def types(root):
    for folder in ["corpus", "user", "inputs", "adversary", "numeric", "roots"]:
        pattern = "disk_*.yu" if folder == "user" else "*.yu"
        yield from sorted((root / folder).rglob(pattern))
    yield from examples()
    yield from sorted(Path("examples/stats").glob("*.yu"))


def coverage(root):
    yield from sorted(Path("examples/stats").glob("*.yu"))
    for folder in ("guide", "batches"):
        yield from sorted((root / "inputs" / folder).glob("*.yu"))
    yield root / "inputs/exports.yu"
    yield from sorted((root / "numeric").glob("*.yu"))
    yield from examples()
    yield from sorted((root / "corpus").rglob("*.yu"), key=str)
    yield from sorted((root / "adversary").glob("*.yu"))
    yield from sorted((root / "user").glob("disk_*.yu"))


def commands(root):
    inputs = root / "inputs"
    extra = root / "adversary"
    for source in [
        *sorted(Path("examples/stats").glob("*.yu")),
        *sorted(inputs.glob("*/*.yu")), inputs / "exports.yu",
        *sorted(extra.glob("*.yu")),
    ]:
        yield ["run", source]
    for source in (
        inputs / "small/05.yu", extra / "016.yu", inputs / "small/02.yu",
        "examples/stats/regression.yu", "examples/stats/methods.yu",
    ):
        for limit in [0, 1, 2, 3, 4, 8, 16, 32]:
            yield ["run", "--depth", str(limit), source]
        yield ["run", "--print-roots", source]
        for host in ["unsupported", "mock-server"]:
            yield ["run", "--host", host, source]
        yield ["check", "--types-full", source]
    for name, table in [("iris", "iris.csv"), ("airquality", "air.csv")]:
        yield ["run", f"examples/stats/{name}.yu", "--", root / table]
    for index in [0, 1, 5, 15, 24, 44, 54, 66, 80]:
        yield ["run", "--experimental-cps", extra / f"{index:03d}.yu"]
    for source in sorted((root / "user").glob("disk_*.yu")):
        yield ["run", source]
    yield ["run", root / "user/wrapper.yu"]


def compare(before, after, args):
    binary = "yulang" if "--experimental-cps" in args else "cli"
    responses = []
    for folder in (before, after):
        proc = subprocess.run([folder / binary, *args], capture_output=True, timeout=120)
        if proc.returncode not in (0, 1):
            raise RuntimeError((args, proc.returncode, proc.stderr[:500]))
        responses.append((proc.returncode, proc.stdout, proc.stderr))
    if responses[0] != responses[1]:
        raise AssertionError((args, [entry[0] for entry in responses]))
    return responses[0][0]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["generate", "types", "commands", "coverage"])
    parser.add_argument("root", type=Path)
    parser.add_argument("builds", nargs="*", type=Path)
    args = parser.parse_args()
    root = args.root.resolve()
    if args.mode == "generate":
        generate(root)
    elif len(args.builds) != 2:
        parser.error("specify the before and after build directories")
    else:
        for required in ["corpus", "numeric", "user", "inputs", "roots", "adversary"]:
            if not list((root / required).rglob("*.yu")):
                raise ValueError(f"Missing workloads in {required}")
        if args.mode == "coverage":
            inputs = list(coverage(root))
            results = [
                subprocess.run([build / "cps_compare", "--coverage", *inputs],
                               check=True, capture_output=True, timeout=1200)
                for build in args.builds
            ]
            if results[0].stdout != results[1].stdout or results[0].stderr != results[1].stderr:
                raise AssertionError("Execution choices differ")
            print(results[0].stdout.decode().splitlines()[-1])
        else:
            if args.mode == "types":
                inputs = (["check", "--types-full", p] for p in types(root))
            else:
                for file in ("iris.csv", "air.csv"):
                    if not (root / file).is_file():
                        raise ValueError(f"Missing CSV input {file}")
                inputs = commands(root)
            print(Counter(compare(*args.builds, cmd) for cmd in inputs))
