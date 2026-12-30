#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
here=$(realpath "$(dirname "$0")")
d=$1
previous=$here/../2026-12-30-ssa
affine=$here/../2026-12-30-affine-handlers
bash "$here/../2026-12-30-architecture-trials/inputs.sh" "$d/pre"
python3 -B "$previous/cases.py" "$d/previous"
python3 -B "$previous/edges.py" "$d/cuts"
python3 -B "$affine/cases.py" "$d/edges" edges
python3 -B "$affine/cases.py" "$d/timed" timed
mkdir "$d/compare"
for tag in mixed_65536 branch_65536 computed_65536; do
    cp "$d/previous/$tag".{yu,out} "$d/compare/"
done
for tag in first_65536_{0,128,2048,32768}_0 reply_65536_{65535,131072} skip_65536_49152 first_2048_1023_1; do
    cp "$d/timed/$tag".{yu,out} "$d/compare/"
done
cp "$here/batch.yu" "$d/compare/batch_65536.yu"
python3 -B -c 'print(sum(7*j + sum(range(j,32769)) for j in range(12)))' > "$d/compare/batch_65536.out"
