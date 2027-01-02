#!/usr/bin/env bash
set -euo pipefail
d=$(realpath "$1")
out=$(realpath "$2")
v=notes/verification
unset YUAMI_STANDARD_HEADERS YULANG_CACHE YUAMI_CACHE LONG_CASES YUMARK_FONTS YUMARK_BODY_FONTS
for start in before after;do
    end=before
    if [[ "$start" == before ]];then end=after;fi
    sed '/^    with ExitStack() as stack:/i\    if case not in ("equations","paragraphs"): continue' \
        "$v/2027-01-02-selection-reads/process.py" |
        timeout 145 taskset -c "${CPU:-8}" python3 -B - "$d" "$start" "$end" > "$out/long-$start.csv"
    test "$(wc -l < "$out/long-$start.csv")" -eq 133
    python3 -B "$v/2027-01-01-vm-literals/summary.py" "$out/long-$start.csv"
done
