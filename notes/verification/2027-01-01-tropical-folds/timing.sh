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
cases = sorted((root / "paths").glob("*.yu"))\
cases += [root / "blocks" / (s+".yu") for s in ("plain64", "plain4096", "local64", "local4096", "cut", "product")]\
cases += sorted((root / "inputs/control").glob("*.yu"))\
assert len(cases) == len(set(cases)) == 50' \
    -e '/if session == 0:/,+1d' \
    "$prev/measure.py" >"$d/measure.py"
sed 's/len(rows) == 205/len(rows) == 300/' "$prev/summarize.py" >"$d/summarize.py"
for mode in plain jit; do
    for pair in "$3:0" "$4:1"; do
        cpu=${pair%:*}
        taskset -c "$cpu" python3 -B "$d/measure.py" "$d" "$mode" "${pair#*:}" >"$out/$mode-$cpu.csv"
    done
done
python3 -B "$d/summarize.py" "$out" "$d" "$3" "$4" >"$out/results.tsv"
for cpu in "$3" "$4"; do
    taskset -c "$cpu" python3 -B "$here/reference.py" "$d/paths" >"$out/python-$cpu.tsv"
    taskset -c "$cpu" node "$here/reference.cjs" "$d/paths" >"$out/node-$cpu.tsv"
    diff -u <(cut -f1-3 "$out/python-$cpu.tsv") <(cut -f1-3 "$out/node-$cpu.tsv")
done
sed 's|^names = .*|names = ["paths/paths65536", "paths/skip65536", "paths/clock65536", "paths/cycle8_64", "paths/mixed_path", "blocks/local64"]|' \
    "$here/../2027-01-01-wide-resume/sequence.py" >"$d/sequence.py"
taskset -c "$3" python3 -B "$d/sequence.py" "$d" >"$out/sequence.tsv"
test "$(wc -l <"$out/sequence.tsv")" = 73
