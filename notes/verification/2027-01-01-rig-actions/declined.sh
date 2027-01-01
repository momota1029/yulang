#!/usr/bin/env bash
# Replay the cases outside the recognized Boolean and tropical actions.
set -euo pipefail
ulimit -s 65536
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off PYTHONDONTWRITEBYTECODE=1
here=$(realpath "$(dirname "$0")")
d=$(realpath "$1")
out=$(realpath "$2")
sed -e 's|^names = .*|names = ["bools/complement", "bools/indexed", "bools/xor", "paths/mixed_path"]|' \
    -e 's/range(-4, 9)/range(-32, 9)/' -e 's/times\[4:/times[32:/' \
    "$here/../2027-01-01-wide-resume/sequence.py" >"$d/declined.py"
for cpu in "$3" "$4"; do
    taskset -c "$cpu" python3 -B "$d/declined.py" "$d" >"$out/declined-$cpu.tsv"
    test "$(wc -l <"$out/declined-$cpu.tsv")" = 49
done
