#!/usr/bin/env python3
"""Exercise the band boundary of `with:` methods and role members in the ordinary CLI.

Pass a release yulang executable, and optionally an older one as --before.
Each case holds a library file of another band (`ops.yu`) and an entry file.
A case that must be refused has to fail in both `check` and `run`, with nothing
on the standard output of `run`. An accepted case lists its whole output.
The last lines sum up the rows whose result differs from the expected one.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import tempfile

METHODS = """pub struct p {v: int} with:
    pub q.sm = 1
    our q.hm = 2
    our q.sized n = q.v + n
    our q.lt(other: p) = q.v < other.v
    my q.secret = 5
    pub q.all = q.hm + q.secret
pub mkp() = p {v: 1,}
pub use_hidden(x: p) = x.hm
pub generic x = x.hm
pub inside() = generic(mkp())
"""

TUPLE = """pub struct t(int, int) with:
    pub q.ts = 1
    our q.th = 2
pub mkt() = t(1, 2)
"""

PARAMETRIC = """pub type w 'a with:
    struct self {inner: 'a}
    pub q.ws = 1
    our q.wh = 2
pub mkw() = w {inner: 1,}
"""

LOOP = """pub struct bag {xs: list int} with:
    our b.fold z f = b.xs.fold z f
pub mkb() = bag {xs: [1, 2, 3],}
pub total() =
    my $n = 0
    for x in mkb(): &n = $n + x
    $n
"""

LOOP_IMPL = """pub struct bag {xs: list int} with:
    impl Fold:
        type item = int
        our b.fold z f = b.xs.fold z f
pub mkb() = bag {xs: [1, 2, 3],}
"""

ROLE = """pub role r 'a:
    pub a.shown_m: int
    our a.hid_m: int
impl int: r:
    our x.shown_m = 1
    our x.hid_m = 2
pub struct own {v: int}
impl own: r:
    our x.shown_m = 3
    our x.hid_m = 4
pub mko() = own {v: 1,}
pub both(x: 'a) =
    where 'a: r
    x.shown_m + x.hid_m
pub loose x = x.hid_m
pub y = 1
"""

DEFAULTS = """pub role r 'a:
    pub a.base: int
    our a.twice = a.base * 2
    pub a.four = a.twice * 2
impl int: r:
    our x.base = x
pub y = 1
"""

MAKE = """pub role make 'r:
    pub text: str -> 'r
    our quiet: str -> 'r
impl make str:
    our text x = x
    our quiet x = "quiet " + x
pub here(): str = make::quiet "a"
"""

# name, library, entry, output (None when the program must be refused)
CASES = [
    ('struct pub', METHODS, """use realm/ops::mkp
say: mkp().sm
""", '1\n'),
    ('struct our', METHODS, """use realm/ops::mkp
say: mkp().hm
""", None),
    ('struct our with argument', METHODS, """use realm/ops::mkp
say: mkp().sized 3
""", None),
    ('struct our unused', METHODS, """use realm/ops::mkp
our f() = mkp().hm
say 3
""", None),
    ('struct our annotated', METHODS, """use realm/ops::p
our f(x: p) = x.hm
say 3
""", None),
    ('struct our lambda', METHODS, """use realm/ops::mkp
our f = \\() -> mkp().hm
say 3
""", None),
    ('struct our partial', METHODS, """use realm/ops::mkp
our f = mkp().sized
say 3
""", None),
    ('struct our in list', METHODS, """use realm/ops::mkp
say: [mkp()].map \\x -> x.hm
""", None),
    ('struct our open then given', METHODS, """use realm/ops::mkp
our f x = x.hm
say: f(mkp())
""", None),
    ('struct our infix lt', METHODS, """use realm/ops::mkp
say: mkp() < mkp()
""", None),
    ('struct my', METHODS, """use realm/ops::mkp
say: mkp().secret
""", None),
    ('struct pub uses hidden', METHODS, """use realm/ops::mkp
say: mkp().all
""", '7\n'),
    ('library uses hidden', METHODS, """use realm/ops::mkp
use realm/ops::use_hidden
say: use_hidden(mkp())
""", '2\n'),
    ('library generic given its own', METHODS, """use realm/ops::{generic, mkp}
say: generic(mkp())
""", '2\n'),
    ('library generic inside', METHODS, """use realm/ops::inside
say: inside()
""", '2\n'),
    ('own field of the hidden name', METHODS, """struct z {hm: int}
use realm/ops::mkp
say: (z {hm: 9,}).hm
our f x = x.hm
say: f(z {hm: 8,})
""", '9\n8\n'),
    ('own method of the hidden name', METHODS, """use realm/ops::mkp
struct z {w: int} with:
    our q.hm = 7
say: (z {w: 9,}).hm
""", '7\n'),
    ('tuple struct pub', TUPLE, """use realm/ops::mkt
say: mkt().ts
""", '1\n'),
    ('tuple struct our', TUPLE, """use realm/ops::mkt
say: mkt().th
""", None),
    ('type pub', PARAMETRIC, """use realm/ops::mkw
say: mkw().ws
""", '1\n'),
    ('type our', PARAMETRIC, """use realm/ops::mkw
say: mkw().wh
""", None),
    ('same band file', METHODS, """mod ops;
use ops::mkp
say: mkp().hm + mkp().sized 3
""", '6\n'),
    ('same band inline', '', """mod m:
    pub struct p {v: int} with:
        pub q.sm = 1
        our q.hm = 2
        our q.sized n = q.v + n
        our q.lt(other: p) = q.v < other.v
        my q.secret = 5
        pub q.all = q.hm + q.secret
    pub mkp() = p {v: 1,}
    pub use_hidden(x: p) = x.hm
    pub generic x = x.hm
    pub inside() = generic(mkp())
use m::mkp
say: mkp().hm
""", '2\n'),
    ('single file', '', """pub struct p {v: int} with:
    pub q.sm = 1
    our q.hm = 2
    our q.sized n = q.v + n
    our q.lt(other: p) = q.v < other.v
    my q.secret = 5
    pub q.all = q.hm + q.secret
pub mkp() = p {v: 1,}
pub use_hidden(x: p) = x.hm
pub generic x = x.hm
pub inside() = generic(mkp())
say: mkp().hm + mkp().all
""", '9\n'),
    ('our fold for', LOOP, """use realm/ops::mkb
my $n = 0
for x in mkb(): &n = $n + x
say $n
""", '6\n'),
    ('our fold inside', LOOP, """use realm/ops::total
say: total()
""", '6\n'),
    ('our fold direct', LOOP, """use realm/ops::mkb
say: mkb().fold 0 \\a b -> a + b
""", None),
    ('our fold default', LOOP, """use realm/ops::mkb
say: mkb().map \\x -> x + 1
""", '[2, 3, 4]\n'),
    ('pub fold for', 'pub struct bag {xs: list int} with:\n    pub b.fold z f = b.xs.fold z f\npub mkb() = bag {xs: [1, 2, 3],}\npub total() =\n    my $n = 0\n    for x in mkb(): &n = $n + x\n    $n\n', """use realm/ops::mkb
my $n = 0
for x in mkb(): &n = $n + x
say $n
""", '6\n'),
    ('pub fold default', 'pub struct bag {xs: list int} with:\n    pub b.fold z f = b.xs.fold z f\npub mkb() = bag {xs: [1, 2, 3],}\npub total() =\n    my $n = 0\n    for x in mkb(): &n = $n + x\n    $n\n', """use realm/ops::mkb
say: mkb().map \\x -> x + 1
""", '[2, 3, 4]\n'),
    ('impl fold for', LOOP_IMPL, """use realm/ops::mkb
my $n = 0
for x in mkb(): &n = $n + x
say $n
""", '6\n'),
    ('impl fold default', LOOP_IMPL, """use realm/ops::mkb
say: mkb().map \\x -> x + 1
""", '[2, 3, 4]\n'),
    ('role pub', ROLE, """use realm/ops::y
say: 1.shown_m
""", '1\n'),
    ('role our', ROLE, """use realm/ops::y
say: 1.hid_m
""", None),
    ('role our no use of the role', ROLE, """use realm/ops::mko
say: mko().hid_m
""", None),
    ('role pub nominal', ROLE, """use realm/ops::mko
say: mko().shown_m
""", '3\n'),
    ('role our unused', ROLE, """use realm/ops::mko
our f() = mko().hid_m
say 3
""", None),
    ('role our open', ROLE, """use realm/ops::mko
our f x = x.hid_m
say: f(mko())
""", None),
    ('role generic of the library', ROLE, """use realm/ops::both
say: both 1
""", '3\n'),
    ('role loose of the library', ROLE, """use realm/ops::loose
say: loose 1
""", '2\n'),
    ('role our own field', ROLE, """use realm/ops::mko
struct z {hid_m: int}
say: (z {hid_m: 5,}).hid_m
""", '5\n'),
    ('role our own method', ROLE, """use realm/ops::mko
struct z {w: int} with:
    our q.hid_m = 5
say: (z {w: 5,}).hid_m
""", '5\n'),
    ('role our same name in own role', ROLE, """use realm/ops::mko
role mine 'a:
    our a.hid_m: str
impl int: mine:
    our x.hid_m = "mine"
say: 1.hid_m
""", 'mine\n'),
    ('impl outside, whole', ROLE, """use realm/ops::y
struct z {w: int}
impl z: r:
    our x.shown_m = 5
    our x.hid_m = 6
say 3
""", None),
    ('impl outside, missing', ROLE, """use realm/ops::y
struct z {w: int}
impl z: r:
    our x.shown_m = 5
say 3
""", None),
    ('impl outside, hidden default', DEFAULTS, """use realm/ops::y
struct z {w: int}
impl z: r:
    our x.base = x.w
say: (z {w: 5,}).four
""", '20\n'),
    ('impl outside, override hidden', DEFAULTS, """use realm/ops::y
struct z {w: int}
impl z: r:
    our x.base = x.w
    our x.twice = 1
say 3
""", None),
    ('hidden default called', DEFAULTS, """use realm/ops::y
say: 5.twice
""", None),
    ('default inside', DEFAULTS, """use realm/ops::y
say: 5.four
""", '20\n'),
    ('role our where', ROLE, """use realm/ops::y
our f(x: 'a) =
    where 'a: r
    x.hid_m
say: f 1
""", None),
    ('role pub where', ROLE, """use realm/ops::y
our f(x: 'a) =
    where 'a: r
    x.shown_m
say: f 1
""", '1\n'),
    ('result pub', MAKE, """use realm/ops::here
our f(): str = make::text "a"
say: f()
""", 'a\n'),
    ('result our', MAKE, """use realm/ops::here
our f(): str = make::quiet "a"
say: f()
""", None),
    ('result our value', MAKE, """use realm/ops::here
our f: str -> str = make::quiet
say: f "a"
""", None),
    ('result pub use', MAKE, """use realm/ops::here
use make::text
our f(): str = text "a"
say: f()
""", 'a\n'),
    ('result our use', MAKE, """use realm/ops::here
use make::quiet
say 3
""", None),
    ('result our glob', MAKE, """use realm/ops::here
use make::*
our f(): str = quiet "a"
say 3
""", None),
    ('result pub glob', MAKE, """use realm/ops::here
use make::*
our quiet x = x + "!"
our f(): str = quiet(text "a")
say: f()
""", 'a!\n'),
    ('result our inside', MAKE, """use realm/ops::here
say: here()
""", 'quiet a\n'),
    ('result impl outside', MAKE, """use realm/ops::here
impl make int:
    our text x = 1
    our quiet x = 2
say 3
""", None),
    ('role same band', 'pub f() = 1.hid_m\npub g x = x.hid_m\n', """mod ops;
use ops::*
pub role r 'a:
    pub a.shown_m: int
    our a.hid_m: int
impl int: r:
    our x.shown_m = 1
    our x.hid_m = 2
pub struct own {v: int}
impl own: r:
    our x.shown_m = 3
    our x.hid_m = 4
pub mko() = own {v: 1,}
pub both(x: 'a) =
    where 'a: r
    x.shown_m + x.hid_m
pub loose x = x.hid_m
pub y = 1
say: f() + g 1 + 1.hid_m
""", '6\n'),
    ('result same band', 'pub f(): str = make::quiet "a"\n', """mod ops;
use ops::*
pub role make 'r:
    pub text: str -> 'r
    our quiet: str -> 'r
impl make str:
    our text x = x
    our quiet x = "quiet " + x
pub here(): str = make::quiet "a"
say: f()
""", 'quiet a\n'),
    ('library generic on own our method', 'pub gen x = x.label\n', """use realm/ops::gen
struct z {w: int} with:
    our q.label = 7
say: gen(z {w: 1,})
""", None),
    ('library generic on own pub method', 'pub gen x = x.label\n', """use realm/ops::gen
struct z {w: int} with:
    pub q.label = 7
say: gen(z {w: 1,})
""", '7\n'),
    ('library role on own type', "pub role lab 'a:\n    pub a.label: int\npub gen(x: 'a) =\n    where 'a: lab\n    x.label + 1\n", """use realm/ops::gen
struct z {w: int}
impl z: lab:
    our q.label = 7
say: gen(z {w: 1,})
""", '8\n'),
    ('library loop on own our fold', 'pub add xs =\n    my $n = 0\n    for x in xs: &n = $n + x\n    $n\n', """use realm/ops::add
pub struct bag {xs: list int} with:
    our b.fold z f = b.xs.fold z f
pub mkb() = bag {xs: [1, 2, 3],}
our total() =
    my $n = 0
    for x in mkb(): &n = $n + x
    $n
say: add(mkb())
""", '6\n'),
]


def execute(exe, library, entry):
    with tempfile.TemporaryDirectory(prefix="yu-band-members-") as tmp:
        root = Path(tmp)
        env = {
            **os.environ,
            "YULANG_CACHE": "off",
            "HOME": str(root / "home"),
            "YULANG_LIB_DIR": str(root / "lib"),
            "XDG_CACHE_HOME": str(root / "cache"),
        }
        (root / "main.yu").write_text(entry)
        if library:
            (root / "ops.yu").write_text(library)
        return [
            subprocess.run(
                [str(exe), command, "main.yu"], cwd=root, env=env,
                text=True, capture_output=True, timeout=60,
            )
            for command in ("check", "run")
        ]


def result(exe, case):
    _, library, entry, expected = case
    check, run = execute(exe, library, entry)
    if expected is None:
        ok = check.returncode == run.returncode == 1 and not run.stdout
    else:
        ok = check.returncode == run.returncode == 0 and run.stdout == expected
    shown = run.stdout if run.returncode == 0 else run.stderr
    return ok, " ".join(shown.split())[:70]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path)
    parser.add_argument("--before", type=Path)
    args = parser.parse_args()
    wrong = 0
    for label, exe in (("before", args.before), ("candidate", args.executable)):
        if exe is None:
            continue
        with ThreadPoolExecutor(8) as pool:
            rows = list(pool.map(lambda case: result(exe.resolve(), case), CASES))
        wrong = sum(not ok for ok, _ in rows)
        for case, (ok, shown) in zip(CASES, rows):
            print(label, "ok   " if ok else "WRONG", f"{case[0]:34}", shown)
        print(label, "differs in", wrong, "of", len(CASES))
    return int(bool(wrong))


if __name__ == "__main__":
    raise SystemExit(main())
