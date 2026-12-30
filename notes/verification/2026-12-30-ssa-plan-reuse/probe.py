from collections import defaultdict
from pathlib import Path
from statistics import median
import subprocess
import sys

p = Path(sys.argv[1]).resolve()
if p.is_dir():
    print("case pair seed trial ns generation_ns native_steps")
    for case in ("reply", "product"):
        for pair in range(6):
            order = ["long", "short"]
            if pair % 2:
                order.reverse()
            for seed in order:
                cmd = [p/"probe", p/"compare"/(case+".yu"), seed]
                for line in subprocess.check_output(cmd, timeout=60, text=True).splitlines():
                    print(case, pair, seed, line, flush=True)
else:
    data = defaultdict(lambda: defaultdict(list))
    for line in p.read_text().splitlines()[1:]:
        case, pair, seed, trial, ns, gen, native = line.split()
        assert int(native) == (65536 if seed == "long" else 0)
        assert (int(gen) > 0) == (seed == "long")
        data[case, seed][pair].append((int(trial), int(ns), int(gen)))
    print("case seed warm_ms min max generation_ms min max")
    assert len(data) == 4
    for key, pairs in sorted(data.items()):
        assert len(pairs) == 6
        t, g = [], []
        for rows in pairs.values():
            assert [x[0] for x in rows] == list(range(16))
            t.append(median(x[1] for x in rows[8:]))
            g.append(rows[0][2])
        print(*key, *(round(f(a)/1e6, 6) for a in (t, g) for f in (median, min, max)))
