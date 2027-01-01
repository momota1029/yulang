#!/usr/bin/env bash
# Repeat the cases where timing differences depended on the CPU.
set -euo pipefail
ulimit -s 65536
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off PYTHONDONTWRITEBYTECODE=1
here=$(realpath "$(dirname "$0")")
d=$(realpath "$1")
out=$(realpath "$2")
sed -e 's|^names = .*|names = ["finite/index_arm", "finite/indexed_bit", "bools/indexed", "finite/ring63", "inputs/control/bank", "inputs/control/errors"]|' \
    -e 's/range(-4, 9)/range(-32, 9)/' -e 's/times\[4:/times[32:/' \
    -e '/^        answer = /c\        answer = {"inputs/control/bank": "5170300", "inputs/control/errors": "-6666"}.get(name) or (root / name).with_suffix(".out").read_text().strip()' \
    "$here/../2027-01-01-wide-resume/sequence.py" >"$d/jit-extra.py"
sed -e 's/"before"/"after"/' -e 's/"latest"/"normal"/' \
    "$d/jit-extra.py" >"$d/plain-extra.py"
for mode in plain jit; do
    for cpu in "$3" "$4"; do
        taskset -c "$cpu" python3 -B "$d/$mode-extra.py" "$d" >"$out/$mode-extra-$cpu.tsv"
        test "$(wc -l <"$out/$mode-extra-$cpu.tsv")" = 73
    done
done
