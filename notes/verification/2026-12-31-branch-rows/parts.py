"""With fresh programs, compare a printed constant, a producer and several consumers."""
import csv
from pathlib import Path
from statistics import median
from subprocess import Popen, PIPE
import os
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "2026-12-31-first-traversal"))
from cold import sessions, samples, request


def measure(root):
    assert len(os.sched_getaffinity(0)) == 1
    folder = root / 'parts'
    folder.mkdir()
    source = root / 'cases'
    inputs = {}
    for key in ('scan', 'repeat', 'branch'):
        inputs[key] = (source / (key + '.out')).read_text()
        (folder / (key + '.yu')).write_text((source / (key + '.yu')).read_text())
    inputs['literal'] = inputs['scan']
    (folder / 'literal.yu').write_text("say: " + inputs['literal'])
    line = (source / 'scan.yu').read_text().splitlines()[0]
    inputs['produce'] = "4096\n"
    (folder / 'produce.yu').write_text(line + "\nsay: builtin::length xs\n")
    inputs['linear'] = inputs['produce']
    (folder / 'linear.yu').write_text("my xs = (0..<4096).map: \\i -> (i,i+1)\nsay: builtin::length xs\n")
    out = csv.writer(sys.stdout, lineterminator='\n')
    out.writerow(['case', 'session', 'sample', 'ns', 'cpu_ns'])
    keys = list(inputs)
    for session in sessions:
        with Popen([root / 'run-cold-jit'], text=True, cwd=folder, stdin=PIPE,
                   stdout=PIPE, env=dict(os.environ, YUAMI_CACHE='off', YULANG_CACHE='off')) as p:
            for sample in samples:
                start = (session + sample) % len(keys)
                for key in keys[start:] + keys[:start]:
                    out.writerow([key, session, sample, *request(p, 'run', key, inputs[key])])
            for key in keys:
                request(p, 'check', key, inputs[key])
            p.stdin.close()
            assert p.wait(timeout=10) == 0


def report(path):
    with path.open() as f:
        data = list(csv.DictReader(f))
    assert len(data) == 6 * len(sessions) * len(samples)
    print("case clock median_us min_us max_us")
    for name in sorted({r['case'] for r in data}):
        for field in ('ns', 'cpu_ns'):
            groups = []
            for s in sessions:
                group = [r for r in data if r['case'] == name and int(r['session']) == s]
                assert [int(r['sample']) for r in group] == list(samples)
                groups.append(median(int(r[field]) for r in group) / 1000)
            print(name, field, median(groups), min(groups), max(groups))


if __name__ == "__main__":
    p = Path(sys.argv[1]).resolve()
    measure(p) if p.is_dir() else report(p)
