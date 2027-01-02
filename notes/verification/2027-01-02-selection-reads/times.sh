#!/usr/bin/env bash
# Run from the repository root with both checked distributions and warmed builds.
set -euo pipefail
d=$(realpath "$1")
out=$(realpath "$2")
here=$(realpath "$(dirname "$0")")
v=notes/verification
last="$v/2027-01-01-vm-literals"
export CPU=${CPU:-8}
unset YUAMI_STANDARD_HEADERS YULANG_CACHE YUAMI_CACHE LONG_CASES YUMARK_FONTS YUMARK_BODY_FONTS
ulimit -s 65536
date -u
uptime
timeout 120 taskset -c "$CPU" python3 -B "$d/old/$last/bench.py" "$d" 48 before after > "$out/vm.csv"
timeout 100 python3 -B "$v/2027-01-02-print-blocks/wall.py" "$d" time repeat > "$out/wall.csv"
date -u
uptime
python3 -B "$last/summary.py" "$out/vm.csv" "$out/wall.csv"
timeout 120 taskset -c "$CPU" python3 -B "$d/old/$last/bench.py" "$d" 48 after before > "$out/reverse.csv"
date -u
uptime
timeout 140 taskset -c "$CPU" python3 -B "$v/2027-01-02-vm-scalar-dispatch/batch.py" "$d" 48 before after > "$out/batch.csv"
date -u
uptime
LONG_CASES=1 timeout 140 taskset -c "$CPU" python3 -B "$d/old/$last/bench.py" "$d" 32 after before > "$out/long.csv"
date -u
uptime
sed -e 's/if tag == "repeat":/if tag == "extended":/' \
    -e 's/for trial in range(6):/for trial in range(19):/' \
    -e 's/\["before", "after", "typst"\]/["after", "before"]/' \
    "$v/2027-01-02-bundled-print/measure.py" | timeout 80 python3 -B - "$d" time extended > "$out/extended.csv"
date -u
uptime
python3 -B "$last/summary.py" "$out/reverse.csv" "$out/batch.csv" "$out/long.csv" "$out/extended.csv"
timeout 218 bash -ec '
    for version in before after; do
        other=after
        if [[ "$version" == after ]]; then other=before; fi
        taskset -c "${CPU2:-16}" python3 -B "$1/process.py" "$2" "$version" "$other" > "$3/from-$version.csv"
        date -u
        uptime
    done
' -- "$here" "$d" "$out"
python3 -B "$last/summary.py" "$out/from-before.csv" "$out/from-after.csv"
