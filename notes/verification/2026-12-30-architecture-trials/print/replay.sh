#!/usr/bin/env bash
# $1 = new output dir, $2 = release CLI, $3 = instrumented CLI, $4 = optional CPU
set -euo pipefail
ulimit -s 65536
here=$(realpath "$(dirname "$0")")
mkdir "${1:?new directory}"
d=$(realpath "$1")
mkdir "$d/logs"
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off SOURCE_DATE_EPOCH=1798588800
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 RAYON_NUM_THREADS=1 MKL_NUM_THREADS=1
unset YUMARK_FONTS
python3 -B - "$here" "$d" <<'PY'
from pathlib import Path
from runpy import run_path
import sys
here, d = map(Path,sys.argv[1:])
article = run_path(str(here.parents[1]/"2026-12-30-article-edits/edit.py"))["article"]
(d/"en-full.yu").write_text(article("off",0))
PY
src=${EVIDENCE:-$HOME/yulang-evidence-20261230}
cp "$src/print/sources/sheet.yu" "$d/ja-full.yu"
head -n14 "$d/en-full.yu" >"$d/en.yu"
head -n10 "$d/ja-full.yu" >"$d/ja.yu"
(cd "$d" && sha256sum -c "$here/sources.sha256")
if [[ ${PREPARE_ONLY:-0} == 1 ]]; then exit 0; fi
for k in en en-full ja ja-full; do
    if [[ $k == ja ]]; then
        export YUMARK_FONTS="$d/fonts"
        bash "$src/print/fonts.sh"
    fi
    taskset -c "${4:-10}" valgrind --quiet --tool=callgrind --callgrind-out-file="$d/$k.ir" \
        "$2" run "$d/$k.yu" -o "$d/$k.pdf"
    callgrind_annotate --inclusive=yes --tree=calling --auto=no --threshold=99 "$d/$k.ir" >"$d/$k.txt"
    "$3" run "$d/$k.yu" -o "$d/logs/$k.pdf" 2>"$d/logs/$k.log"
    cmp "$d/$k.pdf" "$d/logs/$k.pdf"
done
python3 -B "$here/cost.py" "$d" | tee "$d/cost.tsv"
python3 -B "$here/join.py" "$d/logs" | tee "$d/summary.txt"
diff -u "$here/summary.txt" "$d/summary.txt"
