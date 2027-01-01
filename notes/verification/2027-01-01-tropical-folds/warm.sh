#!/usr/bin/env bash
# The short run included long outliers even after its four warm-ups.
set -euo pipefail
ulimit -s 65536
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off PYTHONDONTWRITEBYTECODE=1
here=$(realpath "$(dirname "$0")")
d=$(realpath "$1")
out=$(realpath "$2")
sed -e 's|^names = .*|names = ["paths/" + stem for stem in ("two_inputs", "mixed_path", "mismatch", "overflow_path", "paths4096", "paths65536", "skip65536", "clock65536")]|' \
    -e 's/range(-4, 9)/range(-32, 9)/' -e 's/times\[4:/times[32:/' \
    "$here/../2027-01-01-wide-resume/sequence.py" >"$d/warm.py"
sed -e 's/range(13)/range(41)/' -e 's/runs\[4:/runs[32:/g' "$here/reference.py" >"$d/warm-reference.py"
sed -e 's/i < 13/i < 41/' -e 's/runs.slice(4)/runs.slice(32)/' "$here/reference.cjs" >"$d/warm-reference.cjs"
for cpu in "$3" "$4"; do
    taskset -c "$cpu" python3 -B "$d/warm.py" "$d" >"$out/warm-$cpu.tsv"
    test "$(wc -l <"$out/warm-$cpu.tsv")" = 97
    taskset -c "$cpu" python3 -B "$d/warm-reference.py" "$d/paths" >"$out/warm-python-$cpu.tsv"
    taskset -c "$cpu" node "$d/warm-reference.cjs" "$d/paths" >"$out/warm-node-$cpu.tsv"
    for lang in python node; do
        diff -u <(cut -f1-3 "$out/$lang-$cpu.tsv") <(cut -f1-3 "$out/warm-$lang-$cpu.tsv")
    done
done
