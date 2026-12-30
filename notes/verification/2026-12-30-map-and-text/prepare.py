"""Construct the measurements and small executable equivalence cases."""
import json
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
root = Path(sys.argv[1]).resolve()
cases = root / "cases"
cases.mkdir()
compare = root / "compare"
subprocess.run([sys.executable, "-B", here.parent / "2026-12-30-architecture-trials/map/cases.py",
                compare], check=True)


def sample(name):
    return (here / "samples" / (name + ".yu")).read_text()


def write(name, src, expected, folder=cases):
    (folder / (name + ".yu")).write_text(src.rstrip() + "\n")
    (folder / (name + ".out")).write_text(str(expected) + "\n")


def digest(table):
    h = 0
    for k, v in sorted(table.items()):
        h = (h*31+k*3+v) % 1000003
    return h


orig = {i*233 % 1021: i+1 for i in range(1021)}
initial = digest(orig)
write("create", sample("create"), (len(orig), initial))
hits = [orig[i*421 % 1531] for i in range(16384) if i*421 % 1531 in orig]
write("probe", sample("probe"), (len(hits), sum(hits)))
changed = orig.copy()
changed.update({i*307 % 1021: i+7 for i in range(2048)})
write("replace", sample("replace"), (initial, digest(changed)))
rest = orig.copy()
for i in range(511):
    rest.pop(i*317 % 1021)
write("remove", sample("remove"), (initial, len(rest), digest(rest)))

daily = here.parent / "2026-12-30-ssa-callbacks/daily"
log = (daily / "log.yu").read_text().split("\n", 1)[1]
words = (daily / "wordcount.yu").read_text().split("\n", 1)[1]
text = "\n".join(f"2026-12-30 level={'INFO' if i%7 else 'ERROR'} ms={i*37%500} path=/a/b"
                 for i in range(1500))
total = sum(i*37 % 500 for i in range(0, 1500, 7))
head, body = log.split("my f (s: str)")
write("log", log, total)
write("generate", head + "say: text.len", len(text))
write("parse", f"my text = {json.dumps(text)}\nmy f (s: str)" + body, total)
write("wordcount", words, 8250)
write("score", sample("score"), 39500)
write("append", sample("append"), 4*sum(range(8192)))

for name, body, call, expected in [
        ("captured", "my build n = \\x y -> x*n+y", "(build 3)", 4),
        ("partial", "my tri z x y = x*z+y", "(tri 7)", 8),
        ("four", "my four a b c d = a*2+b+c+d", "four", 5)]:
    src = sample("append").replace(r"(\x y -> x*3+y)", call)
    if name == "four":
        src = src.replace("f i i", "f i i i i")
    write(name, body + "\n" + src, expected*sum(range(8192)))

for name, value in dict(capture=0, curried="33\n37", tri=123, overflow=12000000000000000007,
                        join="xyλ", four=7237, partial=923, suspend=14).items():
    write("call-" + name, sample(name), value, compare)

for n in (0, 1, 31, 32, 33, 80):
    a = r'''my item i = "行" + (if std::int::mod i 3 == 0: "甲" else: "") + ":" + (i-19).show
say: ((0..<N).map item).join "|"'''
    write(f"format-{n}", a.replace("N", str(n)),
          "|".join(f"行{'甲' if i % 3 == 0 else ''}:{i-19}" for i in range(n)), compare)
write("state", r'''my $seen = 0
my rows = (0..<48).map: \i ->
    &seen += 1
    "n=" + ($seen+i).show
say: (rows[47], $seen)''', '(n=95, 48)', compare)
write("pairs", r'''use std::data::map::*
my lt (a:int) (b:int) = a < b
my bump m (k,n) = insert m k: case get m k:
    just v -> v*3+n
    nil -> n
my seed = insert (empty lt) 3 7
my xs = [(3,1),(2,5),(3,8),(8,12),(8,1),(3,2)]
my result = xs.fold seed bump
say: (to_list seed, to_list result)''', '([(3, 7)], [(2, 5), (3, 224), (8, 37)])', compare)
write("captured-int", r'''use std::data::map::*
my lt (a:int) (b:int) = a < b
my bump (delta:int) =
    [1, 2, 1, 3, 2, 1].fold (empty lt) \m k ->
        insert m k: case get m k:
            just v -> v+delta
            nil -> k
say: to_list (bump 17)''', '[(1, 35), (2, 19), (3, 3)]', compare)
(compare / "abort.yu").write_text(r'''my item i = if i == 47: builtin::abort "late" else: "ID " + i.show
say: ((0..<64).map item).join "|"
''')
