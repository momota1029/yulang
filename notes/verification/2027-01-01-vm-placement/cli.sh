#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
d=$1
out=$2
cpu=$3
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
mkdir -p "$out"
/usr/bin/time -a -o "$out/meter.tsv" -f 'cli\t%e\t%x' timeout 170 taskset -c "$cpu" \
    python3 -B "$here/cli.py" "$d" "$4" "$5" >"$out/cli.csv"
python3 -B "$here/../2026-12-31-first-vm/balance.py" "$out/cli.csv" | tee "$out/cli.txt"
