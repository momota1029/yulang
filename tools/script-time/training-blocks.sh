#!/usr/bin/env bash
# End-to-end comparison of example 22 on Linux, run from the repository root.
set -eu
yu=${CARGO_TARGET_DIR:-target}/release/yulang
script=examples/22_variable_fit.yu
cpu=${1:-8}
d=$(mktemp -d)
cleanup_training_inputs() {
    rm -f "$d"/{train.csv,test.csv,large.csv,reference.out,cached.out,reread.out,times}
    rmdir "$d"
}
trap cleanup_training_inputs EXIT

python3 -B - "$d" <<'PY'
from pathlib import Path
import sys

sys.path.insert(0, "tools/script-time")
from compare import fit_files

def decimal_fields(row):
    *xs, label = row.split(",")
    return ",".join([*(format(float(x), ".6f") for x in xs), label])

root = Path(sys.argv[1])
train, test = fit_files(root)
for f in (train, test):
    lines = f.read_text().splitlines()
    f.write_bytes("".join(decimal_fields(row) + "\r\n" for row in lines).encode())
large = root / "large.csv"
large.write_bytes(train.read_bytes() * 8)
assert large.stat().st_size == 1933440 and test.stat().st_size == 15105
PY

for k in 0 1 2 3; do
    if (( k % 2 )); then order="cached reread"; else order="reread cached"; fi
    for mode in $order; do
        opts=()
        if [[ "$mode" == reread ]]; then opts+=(--reread); fi
        /usr/bin/time -f "$k $mode %e %M" -a -o "$d/times" \
          timeout 60 taskset -c "$cpu" "$yu" run "$script" -- "$d/large.csv" "$d/test.csv" "${opts[@]}" > "$d/$mode.out"
        tail -1 "$d/times"
        if (( k )); then cmp "$d/reference.out" "$d/$mode.out"; fi
    done
    cmp "$d/reread.out" "$d/cached.out"
    if (( k == 0 )); then cp "$d/reread.out" "$d/reference.out"; fi
done

python3 -B - "$d" <<'PY'
from pathlib import Path
import statistics
import sys

sys.path.insert(0, "tools/script-time")
from compare import check_fit

root = Path(sys.argv[1])
check_fit({name: root / name for name in ("reread", "cached")})
rows = [line.split() for line in (root / "times").read_text().splitlines()]
assert len(rows) == 8
print("total seconds", sum(float(t) for _, _, t, _ in rows))
for name in ["reread", "cached"]:
    samples = [(float(t), int(rss)) for k, mode, t, rss in rows if int(k) and mode == name]
    assert len(samples) == 3
    for unit, values in zip(["s", "KiB"], zip(*samples)):
        print(name, unit, statistics.median(values), min(values), max(values))
PY
