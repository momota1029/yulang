#!/usr/bin/env bash
# Paired runs. Separate the setup and the first three observations from extensions.
set -euo pipefail
d=$(realpath "$1")
out=$(realpath "$2")
export CPU=${CPU:-8}
v=notes/verification
last="$v/2027-01-01-vm-literals"
cli="$v/2027-01-02-bundled-print/measure.py"
runs="$v/2027-01-02-selection-reads/process.py"
unset YUAMI_STANDARD_HEADERS YULANG_CACHE YUAMI_CACHE LONG_CASES YUMARK_FONTS YUMARK_BODY_FONTS
ulimit -s 65536
date -u
uptime
case "$3" in
    pilot)
        timeout 75 taskset -c "$CPU" python3 -B "$d/old/$last/bench.py" "$d" 3 before after > "$out/pilot.csv"
        sed 's/for trial in range(6):/for trial in range(4):/' "$cli" |
            timeout 75 python3 -B - "$d" time repeat > "$out/wall.csv"
        python3 -B "$last/summary.py" "$out"/{pilot,wall}.csv
        ;;
    extend)
        sed -e 's/if tag == "repeat":/if tag == "extended":/' \
            -e 's/for trial in range(6):/for trial in range(17):/' \
            -e 's/\["before", "after", "typst"\]/["after", "before"]/' "$cli" |
            timeout 90 python3 -B - "$d" time extended > "$out/extended.csv"
        LONG_CASES=1 timeout 85 taskset -c "$CPU" python3 -B "$d/old/$last/bench.py" "$d" 3 after before > "$out/long.csv"
        python3 -B "$last/summary.py" "$out"/{extended,long}.csv
        for start in before after; do
            end=before
            if [[ "$start" == before ]]; then end=after; fi
            date -u
            uptime
            timeout 160 taskset -c "$CPU" python3 -B "$runs" "$d" "$start" "$end" > "$out/from-$start.csv"
            python3 -B "$last/summary.py" "$out/from-$start.csv"
        done
        ;;
    *) exit 2 ;;
esac
date -u
uptime
