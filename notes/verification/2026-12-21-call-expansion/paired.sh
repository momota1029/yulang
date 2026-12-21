#!/usr/bin/env bash
# One fresh process per pair. Run the two paths consecutively for each input.
set -euo pipefail
cd "$OUT/tree"
source "$OUT/inputs.sh"
paired="$OUT/paired_samples"
mkdir "$paired"
TIMEFORMAT='%3R'
time for i in 0 1 2 3; do
    unset REVERSE
    if [[ $i == 2 ]]; then export REVERSE=1; fi
    taskset -c 8 timeout 60 "$OUT/paired" "${inputs[@]}" >"$paired/$i.txt" 2>"$paired/$i.log"
    for mode in b t; do
        mv "$OUT/article.pdf.$mode" "$paired/$mode$i.pdf"
        cmp "$paired/b0.pdf" "$paired/$mode$i.pdf"
    done
done
python3 - <<'PY'
import json
from pathlib import Path
import os

paired = Path(os.environ['OUT']) / 'paired_samples'
expected = None
controls = ['pair\tinput\tfirst_ns\tsecond_ns']
for i in range(4):
    raw = (paired / f'{i}.txt').read_text().splitlines(True)
    err = (paired / f'{i}.log').read_bytes().splitlines(True)
    assert len(raw) == 85 and len(err) == 42
    for j, prefix in enumerate('tb' if i == 2 else 'bt'):
        lines, checks = raw[:1], []
        for k in range(1+2*j, len(raw), 4):
            lines.extend(raw[k:k+2])
            phase = json.loads(raw[k][1:])
            copy, borrow = phase['constraints'][1], phase['constraints'][0]
            assert (borrow if prefix == 'b' else copy) == 0
            path, size, _, _, words, _, _ = raw[k+1].split()
            checks.append((path, size, words, phase['calls'], copy + borrow))
        if i and j == 0:
            for k, (path, _, _, _, switches) in enumerate(checks):
                if switches == 0:
                    first, second = (raw[4*k + m].split()[2] for m in (2, 4))
                    controls.append(f'{i}\t{Path(path).name}\t{first}\t{second}')
        if expected is None:
            expected = checks, err[j::2]
            assert checks[0][-1] > 0
            for row in checks:
                print(row[0], row[-1])
        assert (checks, err[j::2]) == expected
        (paired / f'{prefix}{i}.txt').write_text(''.join(lines))
(paired / 'order.tsv').write_text('\n'.join(controls) + '\n')
PY
OUT="$paired" python3 "$OUT/analyze.py"
