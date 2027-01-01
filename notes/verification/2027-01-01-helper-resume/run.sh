#!/usr/bin/env bash
# Reuse the paired runner on the union of the two continuation suites.
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off PYTHONDONTWRITEBYTECODE=1
ulimit -s 65536
here=$(realpath "$(dirname "$0")")
prev=$here/../2027-01-01-linear-resume
work=$(realpath "$1")
out=$(realpath "$2")
sed 's/len(cases) == 177/len(cases) == 190/' "$prev/summarize.py" |
    python3 -B - "$work" > "$out/check.tsv"
cp "$work/before/probe.tsv" "$out/old.tsv"
cp "$work/normal/probe.tsv" "$out/new.tsv"
python3 -B "$here/../2027-01-01-unified-vm/check.py" "$work" > "$out/cli.tsv"
python3 -B "$here/counts.py" "$out"
test "${5:-}" != check || exit 0
# Keep the timing harness and case order identical to the previous run.
export FORWARD_NOTES=$(dirname "$here")
sed -e '/^import sys/a import os' -e 's/len(data) == 14/len(data) == 27/' \
    -e 's|Path(__file__).resolve().parents\[1\]|Path(os.environ["FORWARD_NOTES"])|' \
    "$prev/measure.py" > "$work/measure.py"
cp "$prev/timing.sh" "$work/"
bash "$work/timing.sh" "$work" "$out" "$3" "$4"
python3 -B "$here/results.py" "$out" > "$out/results.tsv"
