"""Generate the tree cases and their independent reference results."""
from collections import Counter
from pathlib import Path
from random import Random
import csv
import subprocess
import sys

notes = Path(__file__).resolve().parent.parent
d = Path(sys.argv[1]).resolve()
cases = d / 'cases'
cases.mkdir()
prior = d / 'maps'
prior.mkdir()
subprocess.run([sys.executable, '-B', notes / '2026-12-30-map-and-text/prepare.py', prior], check=True)


def save(case, src, answer):
    (cases / (case+'.yu')).write_text(src.rstrip()+'\n')
    (cases / (case+'.out')).write_text(str(answer)+'\n')


def digest(keys):
    h = 7
    for k in sorted(set(keys)):
        h = (h*31+k) % 1000003
    return h


tree = (notes / '2026-12-31-call-windows/daily/bst.yu').read_text().split('\n', 1)[1]
common, body = tree.split('my f n = walk(')
build = 'my build n = '+body.split(', 7)')[0]+'\n'
keys = [i*7919 % 10007 for i in range(2000)]
save('bst', tree, digest(keys))
save('build', common+build+'''my result = build 2000
say: case result:
    tree::leaf -> -1
    tree::node(l,v,r) -> v''', keys[0])
save('shared', common+build+r'''my a = build 1000
my b = (1000..<2000).fold a \t i -> insert(t, std::int::mod (i*7919) 10007)
say: walk(a,7) + 1000003*walk(b,7)''', digest(keys[:1000])+1000003*digest(keys))
save('direct', common+r'''my xs = (0..<2000).map \i -> std::int::mod (i*7919) 10007
say: walk(xs.fold tree::leaf insert,7)''', digest(keys))
save('repeat', common+build.replace('10007', '97')+'say: walk(build 2000,7)', digest(range(97)))
save('walks', common+build+r'''my a = build 2000
say: (0..<6).fold 0 \s i -> s + walk(a,7)''', 6*digest(keys))

for case in ('create', 'replace', 'remove', 'probe'):
    for ext in ('.yu', '.out'):
        p = prior/'cases'/(case+ext)
        (cases/p.name).write_bytes(p.read_bytes())

rng = Random(241)
for n in (1, 12, 257, 4096):
    words = [f'k{i%n:04}'+'x'*(i%n%13) for i in range(4096)]
    rng.shuffle(words)
    save('words'+str(n), r'''my less (a: str) (b: str) = a < b
my bump m k = std::data::map::insert m k: case std::data::map::get m k:
    opt::just v -> v+1
    opt::nil -> 1
my f (s: str) = ((s.split " ").fold (std::data::map::empty less) bump).fold 0 \h (k,c) -> h+k.len*c*c
'''+'say: f "'+' '.join(words)+'"', sum(len(w)*count**2 for w, count in Counter(words).items()))
    (cases/f'words{n}.txt').write_text(' '.join(words))

# Two off-path programs for the instruction-only comparison.
checks = d/'checks'/'cases'
checks.mkdir(parents=True)
with (notes/'2026-12-30-ssa/daily.csv').open() as f:
    answers = {r['case']: r['result'] for r in csv.DictReader(f) if r['engine'] == 'base'}
for name in ('log', 'knapsack'):
    src = name+'.yu'
    (checks/src).write_bytes((d/'control'/src).read_bytes())
    (checks/(name+'.out')).write_text(answers[name]+'\n')
