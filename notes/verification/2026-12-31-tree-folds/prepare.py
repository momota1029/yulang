"""Build thirteen timed cases and a separate differential test set."""
from pathlib import Path
from random import Random
import shutil
import subprocess
import sys
import trees

here = Path(__file__).resolve().parent
root = Path(sys.argv[1]).resolve()
cases = root / "cases"
compare = root / "compare"
trees.timed(cases)
trees.small(compare)
prior = root / "prior"
prior.mkdir()
subprocess.run([sys.executable, "-B", here.parent / "2026-12-30-map-and-text/prepare.py",
                prior], check=True)
for f in (prior / "compare").iterdir():
    shutil.copyfile(f, compare / ("prior-" + f.name))
for name in ("create", "probe", "remove", "replace", "wordcount"):
    for ext in (".yu", ".out"):
        shutil.copy(prior / "cases" / (name + ext), cases)

# Match the shuffled mixed-4096 input of architecture-trials/map/words.py.
rng = Random(241)
for n in [1, 12, 257, 4096]:
    keys = [f"k{i%n:04}" + "x"*(i%n%13) for i in range(4096)]
    rng.shuffle(keys)
trees.emit(cases, "many", r"""my less (a: str) (b: str) = a < b
my bump m k = std::data::map::insert m k: case std::data::map::get m k:
    opt::just v -> v+1
    opt::nil -> 1
my f (s: str) = ((s.split " ").fold (std::data::map::empty less) bump).fold 0 \h (k,c) -> h+k.len*c*c
""" + 'say: f "' + " ".join(keys) + '"', sum(map(len, keys)))

state = 0
for k in range(1, 2048):
    state = (state*31 + k) % 1000003
trees.emit(cases, "stateful", trees.fold() + r"""
my run t n =
    my $seen = 0
    my record z v =
        &seen = std::int::mod ($seen*31+v) 1000003
        z+v
    my total = walk t n record
    $seen*100+total
my t = build 1 2048
say: (0..<6).fold 0: \s i -> s + run t i
""", 6*(state*100 + sum(range(1, 2048))) + sum(range(6)))

trees.emit(compare, "rollback", trees.fold() + """
my run t =
    my $seen = 0
    my record z v =
        &seen = $seen*10+v
        z*2000000000+v
    my total = walk t 1 record
    $seen*100+total
say: run (build 1 4)
""", 12300 + ((2000000000+1)*2000000000+2)*2000000000+3)
