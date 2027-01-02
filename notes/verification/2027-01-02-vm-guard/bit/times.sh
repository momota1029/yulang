#!/usr/bin/env bash
# Run after the pilot, using its existing warm binaries and the same input.
set -euo pipefail
d=$(realpath "$1")
out=$(realpath "$2")
v=notes/verification
cli="$v/2027-01-02-bundled-print/measure.py"
last="$v/2027-01-01-vm-literals"
unset YUAMI_STANDARD_HEADERS YULANG_CACHE YUAMI_CACHE LONG_CASES YUMARK_FONTS YUMARK_BODY_FONTS
export CPU=${CPU:-8}
date -u
uptime
sed -e 's/if tag == "repeat":/if tag == "extended":/' \
    -e 's/\["before", "after", "typst"\]/["after", "before"]/' "$cli" |
    timeout 90 python3 -B - "$d" time extended > "$out/extended.csv"
timeout 75 taskset -c "$CPU" python3 -B "$v/2027-01-02-integer-operands/tables.py" "$d" > "$out/tables.csv"
for start in before after;do
    end=before
    if [[ "$start" == before ]];then end=after;fi
    sed '/^    with ExitStack() as stack:/i\    if case not in ("math","paper"): continue' \
        "$v/2027-01-02-selection-reads/process.py" |
        timeout 180 taskset -c "$CPU" python3 -B - "$d" "$start" "$end" > "$out/from-$start.csv"
    test "$(wc -l < "$out/from-$start.csv")" -eq 517
    sed '/^for name, (source, n) in cases(d).items():/a\    if name not in ("fit", "effects", "moments"): continue' "$d/old/$last/bench.py" |
        timeout 45 taskset -c "$CPU" python3 -B - "$d" 64 "$start" "$end" > "$out/short-$start.csv"
    date -u
done
python3 -B "$last/summary.py" "$out"/from-{before,after}.csv
