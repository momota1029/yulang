#!/usr/bin/env bash
set -euo pipefail
ulimit -s 65536
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off PYTHONDONTWRITEBYTECODE=1
here=$(realpath "$(dirname "$0")")
d=$(realpath "$1")
if [[ $2 == prepare ]];then
    bash "$here/../2027-01-01-vm-entry/replay.sh" "$d/inputs" 2 0 inputs
    python3 -B "$here/../2027-01-01-vm-paths/special.py" "$d"
    python3 -B "$here/../2027-01-01-unified-vm/coverage.py" "$d"
    exit
fi
r=$d/$2
bash "$here/../2026-12-29-word-counts/link.sh" "$here/compare.rs" "$r/target/release" "$r/check"
timeout 180 "$r/check" "$d"/inputs/*/*.yu "$d"/{special,coverage,cases}/*.yu >"$r/results.tsv"
test "$(wc -l < "$r/results.tsv")" -eq 885
