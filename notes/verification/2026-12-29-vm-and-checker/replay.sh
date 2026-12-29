# Use one mode per experiment. The checkout must contain the implementation history.
set -euo pipefail
ulimit -s 65536
v=$(realpath notes/verification)
d="$v/2026-12-28-name-lookup"
p="$v/2026-12-28-body-storage"
a="$v/2026-12-29-yumark-total"
r="$v/2026-12-29-register-defaults"
log=$(mktemp)
trap 'rm -f "$log"' EXIT
export YUAMI_CACHE=off YULANG_CACHE=off
unset MIMALLOC_ALLOW_THP MIMALLOC_PURGE_DELAY
base=f1d672af8d
common=(16c8d9e858^..b4c000effe)
mode=layered
stack=18c700528e
case ${1:?stack, masks, lists, marks, prefix, combined or decimal} in
    stack) end=$stack ;;
    masks) end=3f000709d7 ;;
    marks) end=07e1b95249 ;;
    prefix) end=d7428a02ba ;;
    lists) end=6972d7771b mode=compare base=2136446280 common=() ;;
    combined) start=$stack end=d7428a02ba mode=compare base=98b8c068ee common=() ;;
    decimal) end=3e3ea6f938 base=98b8c068ee common=("$stack^..d7428a02ba") ;;
    *) exit 2 ;;
esac
bash "$d/measure.sh" "$end" "$mode" "$base" "${start:-$end}" "${common[@]}" | tee "$log"
w=$(awk '/^Workspace /{print $2;exit}' "$log")
test -s "$w/profile.jsonl"
bash "$v/2026-12-28-scheme-attempts/check.sh" "$w"
if [[ $1 == combined ]]; then bash "$v/2026-12-28-preview-metrics/hair.sh" "$w"; fi
bash "$p/bench.sh" "$w" "$w/target" after "$w/before" "$w/fonts" heap both
python3 -B "$p/report.py" "$w"
PYTHONPATH="$a" python3 -B - "$w" <<'PY'
from pathlib import Path
import sys
from joint import pooled
pooled(Path(sys.argv[1]))
PY
if [[ $1 != stack && $1 != masks ]]; then
    (
        cd "$w/before"
        export YUMARK_FONTS="$w/fonts"
        /usr/bin/time -o "$w/meter.tsv" -a -f 'repeat\t%e\t%x' timeout 320 taskset -c 8 \
            python3 -B "$r/repeat.py" "$(cat "$w/workers.last")" \
            "$w/fonts/latinmodern-math.otf" after > "$w/repeat.csv"
        python3 -B "$r/steady.py" "$w/repeat.csv"
    )
fi
if [[ $1 == decimal ]]; then
    bash "$v/2026-12-29-curve-execution/worker.sh" "$w"
fi
