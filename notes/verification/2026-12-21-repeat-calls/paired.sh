#!/usr/bin/env bash
set -euo pipefail
: "${OUT:?}"
sed '/^\[\[ -x /,$d' "$OUT/run.sh" > "$OUT/inputs.sh"
source "$OUT/inputs.sh"
samples="$OUT/paired_samples"
mkdir "$samples"
TIMEFORMAT='%3R'
time for i in 0 1 2 3 4 5 6; do
    unset REVERSE
    if (( i > 0 && i % 2 == 0 )); then export REVERSE=1; fi
    taskset -c 8 timeout 55 "$OUT/paired" "${inputs[@]}" \
        >"$samples/$i.txt" 2>"$samples/$i.log"
    for side in b t; do
        mv "$OUT/$side.pdf" "$samples/$side$i.pdf"
        cmp "$OUT/b0.pdf" "$samples/$side$i.pdf"
    done
done
python3 - <<'PY'
from pathlib import Path
import os
out = Path(os.environ['OUT'])
samples = out / 'paired_samples'
expected = (out / 'b0.log').read_bytes().splitlines(keepends=True)
for i in range(7):
    raw = (samples / f'{i}.txt').read_bytes().splitlines(keepends=True)
    err = (samples / f'{i}.log').read_bytes().splitlines(keepends=True)
    assert len(raw) == 105 and len(err) == 52
    for j, prefix in enumerate('tb' if i in (2, 4, 6) else 'bt'):
        assert err[j::2] == expected
        lines = raw[:1]
        for k in range(1 + 2*j, len(raw), 4):
            lines.extend(raw[k:k+2])
        (samples / f'{prefix}{i}.txt').write_bytes(b''.join(lines))
PY
sed -e 's/range(4)/range(7)/g' -e 's/(1,2,3)/range(1,7)/g' "$OUT/analyze.py" > "$OUT/paired-analyze.py"
OUT="$samples" python3 "$OUT/paired-analyze.py"
