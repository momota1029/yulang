#!/usr/bin/env bash
# One comparison of cold, source-checked CLI outputs and diagnostics.
set -euo pipefail
d=$(realpath "$1")
here=$(realpath "$(dirname "$0")")
out=$(realpath "$2")
ulimit -s 65536
unset YUAMI_STANDARD_HEADERS YULANG_CACHE YUMARK_BODY_FONTS YUMARK_FONTS
export YUAMI_CACHE=off SOURCE_DATE_EPOCH=1800000000
ln -s before "$d/yuami-before"
ln -s after "$d/yuami-after"
mkdir "$d/exact"
(
    cd "$d/exact"
    ln -s ../before base
    ln -s ../after compact
    ln -s ../input input
    ln -s ../fonts fonts
)
bash notes/verification/2027-01-01-math-expansion/check.sh "$d/exact" > "$out/exact.tsv"
python3 -B notes/verification/2027-01-01-math-and-writers/check.py "$d" > "$out/extra.tsv"
python3 -B "$here/cases.py" "$d" before after > "$out/frames.tsv"
python3 -B "$here/slide.py" "$d" > "$out/slide.tsv"
wc -l "$out"/*.tsv
