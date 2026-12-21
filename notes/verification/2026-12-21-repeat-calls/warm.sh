set -euo pipefail
cd "$OUT/tree"
file=examples/yumark_article/main.yu
TIMEFORMAT='%3R'
time REVERSE=1 taskset -c 8 timeout 55 "$OUT/paired" "$file" "$file" \
  >"$OUT/warm.txt" 2>"$OUT/warm.log"
cmp "$OUT/b0.pdf" "$OUT/b.pdf"
cmp "$OUT/b0.pdf" "$OUT/t.pdf"
python3 - <<'PY'
from pathlib import Path
import json
import os
out = Path(os.environ["OUT"])
raw = (out / "warm.txt").read_text().splitlines()[1:]
logs = (out / "warm.log").read_bytes().splitlines()
expected = (out / "b0.log").read_bytes().splitlines()[0]
assert len(raw) == 8 and len(logs) == 4
for i, side in enumerate('tbtb'):
    assert logs[i] == expected.replace(b'.yu 0 ', b'.yu 1 ' if i >= 2 else b'.yu 0 ', 1)
    ns = json.loads(raw[i*2][1:])['ns']
    timing = list(map(int, raw[i*2+1].split()[1:]))
    assert timing[1] == sum(ns)
    print(i//2 + 1, side, timing[1], timing[5], sum(ns[4:13]), sum(ns[25:29]))
PY
