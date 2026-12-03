#!/usr/bin/env bash
# Usage: LEAN_PATH=... bash replay-stress.sh /path/to/c596_file_probe [lean executable]
set -euo pipefail
ROOT=$(cd "$(dirname "$0")"; pwd)
probe=$(realpath "$1")
lean=lean
if [ "$#" -ge 2 ]; then lean=$2; fi
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
python3 "$ROOT/generate_stress.py" "$scratch/fixtures"
cp "$ROOT/ExportStress.lean.txt" "$scratch/ExportStress.lean"
cp "$ROOT/CheckNonCanonical.lean.txt" "$scratch/CheckNonCanonical.lean"
export LC_ALL=C
"$probe" "$scratch"/fixtures/*.yu > "$scratch/rust-tape.tsv" 2> "$scratch/rust-raw.log"
"$lean" -j 1 --trust=0 -DwarningAsError=true --run "$scratch/ExportStress.lean" "$scratch"/fixtures/*.yu > "$scratch/lean-tape.tsv" 2> "$scratch/lean-raw.log"
python3 "$ROOT/check_stress.py" "$scratch" | tee "$scratch/metrics.txt"
cmp "$scratch/metrics.txt" "$ROOT/stress-metrics.txt"
"$probe" "$ROOT"/noncanonical/*.yu > "$scratch/noncanon-rust.tsv" 2> "$scratch/noncanon-rust.log"
grep 'zero recovery' "$scratch/noncanon-rust.log" > "$scratch/noncanon-rust-metrics.txt"
cmp "$scratch/noncanon-rust-metrics.txt" "$ROOT/noncanon-rust-metrics.txt"
"$lean" -j 1 --trust=0 -DwarningAsError=true --run "$scratch/CheckNonCanonical.lean" "$ROOT"/noncanonical/*.yu > "$scratch/noncanon-decode.txt"
cmp "$scratch/noncanon-decode.txt" "$ROOT/noncanon-decode.txt"
C596_CST_DEBUG=1 "$probe" "$ROOT/shadow/quoted-shadow.yu" > "$scratch/shadow-rust-tape.tsv" 2> "$scratch/shadow-rust-cst.log"
cmp "$scratch/shadow-rust-tape.tsv" "$ROOT/shadow/shadow-rust-tape.tsv"
"$lean" -j 1 --trust=0 -DwarningAsError=true --run "$scratch/ExportStress.lean" "$ROOT/shadow/quoted-shadow.yu" > "$scratch/shadow-lean-tape.tsv" 2> "$scratch/shadow-lean-raw.tsv"
for k in ROW PART; do
  cmp <(grep "^$k" "$scratch/shadow-rust-tape.tsv") <(grep "^$k" "$scratch/shadow-lean-tape.tsv")
done
cmp <(grep '^RAW' "$scratch/shadow-rust-cst.log") "$scratch/shadow-lean-raw.tsv"
echo 'PASS 81 stress inputs, five production-only variants and same-spelling body case'
