#!/usr/bin/env bash
set -euo pipefail
d=$(realpath "$1")
out=$(realpath "$2")
v=notes/verification
last="$v/2027-01-01-vm-literals"
unset YUAMI_STANDARD_HEADERS YULANG_CACHE YUAMI_CACHE LONG_CASES YUMARK_FONTS YUMARK_BODY_FONTS
export CPU=${CPU:-8}
# Check each source output in the release CLI. No extra instrumentation.
for version in before after; do
    mkdir -p "$d/access-$version"
    for source in "$v/2027-01-02-integer-operands/tiers.yu" "$last/rows.yu"; do
        case=$(basename "$source" .yu)
        YUAMI_CACHE=off "$d/$version" run --depth 65536 "$source" > "$d/access-$version/$case.out"
    done
done
date -u
uptime
timeout 75 taskset -c "$CPU" python3 -B "$v/2027-01-02-integer-operands/tables.py" "$d" > "$out/tables.csv"
for start in before after;do
    end=before
    if [[ "$start" == before ]];then end=after;fi
    sed '/^    with ExitStack() as stack:/i\    if case not in ("math","paper"): continue' \
        "$v/2027-01-02-selection-reads/process.py" |
        timeout 180 taskset -c "$CPU" python3 -B - "$d" "$start" "$end" > "$out/from-$start.csv"
    test "$(wc -l < "$out/from-$start.csv")" -eq 517
    date -u
done
python3 -B "$last/summary.py" "$out"/from-{before,after}.csv
