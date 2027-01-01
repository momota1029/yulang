#!/usr/bin/env bash
# Reuse the existing paired protocol with both a sweep and negative controls.
set -euo pipefail
ulimit -s 65536
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off PYTHONDONTWRITEBYTECODE=1
here=$(realpath "$(dirname "$0")")
prev=$here/../2027-01-01-matrix-powers
d=$(realpath "$1")
out=$(realpath "$2")
sed -e "s|^notes = .*|notes = Path('$here').resolve().parent|" \
    -e '/^cases = /,/^assert len(cases) == 34/c\
cases = sorted((root / "repeat").glob("*.yu"))\
cases += sorted((root / "cases").glob("b_*.yu"))\
cases += [root / "cases" / (s+".yu") for s in ("r_count48", "r_sum", "r_mutual", "r_mixed", "r_fork", "h_direct")]\
cases += [root / "powers" / (s+".yu") for s in ("shot1027", "shot4097", "period257", "fib16384")]\
cases += sorted((root / "inputs/control").glob("*.yu"))\
assert len(cases) == len(set(cases)) == 54' \
    -e '/if session == 0:/,+1d' \
    "$prev/measure.py" >"$d/measure.py"
sed 's/len(rows) == 205/len(rows) == 324/' "$prev/summarize.py" >"$d/summarize.py"
if [[ ${5:-final} == initial ]]; then
    sed -i '/^assert len(cases) == len(set(cases)) == 54/a cases = [p for p in cases if p.stem not in {"rows7", "rows8", "segments", "selected"}]\nassert len(cases) == 50' "$d/measure.py"
    sed -i 's/len(rows) == 324/len(rows) == 300/' "$d/summarize.py"
fi
for mode in plain jit; do
    for pair in "$3:0" "$4:1"; do
        cpu=${pair%:*}
        taskset -c "$cpu" python3 -B "$d/measure.py" "$d" "$mode" "${pair#*:}" >"$out/$mode-$cpu.csv"
    done
done
python3 -B "$d/summarize.py" "$out" "$d" "$3" "$4" >"$out/results.tsv"
for cpu in "$3" "$4"; do
    taskset -c "$cpu" python3 -B "$here/reference.py" >"$out/python-$cpu.tsv"
    taskset -c "$cpu" node "$here/reference.cjs" >"$out/node-$cpu.tsv"
    diff -u <(cut -f1-2 "$out/python-$cpu.tsv") <(cut -f1-2 "$out/node-$cpu.tsv")
done
if [[ ${5:-final} == final ]]; then
    sed 's|^names = .*|names = ["repeat/rows64", "cases/b_eff_double64", "repeat/rows4096", "cases/r_mutual", "repeat/quadratic", "cases/r_fork"]|' \
        "$here/../2027-01-01-wide-resume/sequence.py" >"$d/sequence.py"
    taskset -c "$3" python3 -B "$d/sequence.py" "$d" >"$out/sequence.tsv"
    test "$(wc -l <"$out/sequence.tsv")" = 73
fi
