#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
d=$(realpath "$1")
out=$2
mkdir -p "$out"
mkdir "$d/compare-checked"
ln -s "$d/after/yuami-checked" "$d/compare-checked/yuami"
ln -s "$d/normal/yuami-checked" "$d/compare-checked/yuami-new"
python3 -B "$here/check.py" "$d" --checked >"$out/check.tsv"
cmp "$out/check.tsv" "$out/../check.tsv"
bash "$here/recheck.sh" "$d" "$out" "$3" checked
bash "$here/recheck.sh" "$d" "$out" "$4" checked
