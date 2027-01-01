#!/usr/bin/env bash
set -euo pipefail
ulimit -s 65536
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off PYTHONDONTWRITEBYTECODE=1
here=$(realpath "$(dirname "$0")")
prev=$here/../2027-01-01-matrix-powers
d=$(realpath "$1")
out=$(realpath "$2")
sed -e "s|^notes = .*|notes = Path('$here').resolve().parent|" \
    -e '/^cases = /,/^assert len(cases) == 34/c\
cases = sorted(p for p in (root / "bools").glob("*.yu") if not p.stem.startswith("vectors_"))\
cases += [root / "paths" / (s+".yu") for s in ("paths64", "paths65536", "skip65536", "clock65536", "negative_path", "mixed_path")]\
cases += [root / "powers" / (s+".yu") for s in ("fib16384", "shot4097", "period257")]\
cases += [root / "extra/rank3.yu"]\
cases += sorted((root / "inputs/control").glob("*.yu"))\
assert len(cases) == len({p.stem for p in cases}) == 50' \
    -e '/if session == 0:/,+1d' "$prev/measure.py" >"$d/measure.py"
sed 's/len(rows) == 205/len(rows) == 300/' "$prev/summarize.py" >"$d/summarize.py"
sed -e 's|^names = .*|names = ["bools/" + stem for stem in ("reach65536", "cycle8_64", "cycle8_4097", "cycle8_65536", "both8_64", "both8_4097", "signed4097")] + ["paths/paths65536"]|' \
    -e 's/range(-4, 9)/range(-32, 9)/' -e 's/times\[4:/times[32:/' \
    "$here/../2027-01-01-wide-resume/sequence.py" >"$d/sequence.py"
for mode in plain jit; do
    for pair in "$3:0" "$4:1"; do
        cpu=${pair%:*}
        taskset -c "$cpu" python3 -B "$d/measure.py" "$d" "$mode" "${pair#*:}" >"$out/$mode-$cpu.csv"
    done
done
python3 -B "$d/summarize.py" "$out" "$d" "$3" "$4" >"$out/results.tsv"
for cpu in "$3" "$4"; do
    taskset -c "$cpu" python3 -B "$d/sequence.py" "$d" >"$out/warm-$cpu.tsv"
    test "$(wc -l <"$out/warm-$cpu.tsv")" = 97
    taskset -c "$cpu" python3 -B "$here/reference.py" "$d/bools" >"$out/python-$cpu.tsv"
    taskset -c "$cpu" node "$here/reference.cjs" "$d/bools" >"$out/node-$cpu.tsv"
    diff -u <(cut -f1-3 "$out/python-$cpu.tsv") <(cut -f1-3 "$out/node-$cpu.tsv")
done
