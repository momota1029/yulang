#!/usr/bin/env bash
# Recheck only the long prose result, on a second CPU with both starting orders.
set -euo pipefail
d=$(realpath "$1")
out=$(realpath "$2")
export CPU2=${CPU2:-16}
unset YUAMI_STANDARD_HEADERS YULANG_CACHE YUAMI_CACHE LONG_CASES YUMARK_FONTS YUMARK_BODY_FONTS
ulimit -s 65536
v=notes/verification
test -e "$d/large/long/article.yu"
date -u
uptime
for start in before after;do
    end=before
    if [[ "$start" == before ]];then end=after;fi
    sed '/^    with ExitStack() as stack:/i\    if case != "paragraphs": continue
        s/range(trials + 1)/range(65)/' "$v/2027-01-02-selection-reads/process.py" |
        timeout 70 taskset -c "$CPU2" python3 -B - "$d" "$start" "$end" > "$out/prose-$start.csv"
    test "$(wc -l < "$out/prose-$start.csv")" -eq 131
    python3 -B "$v/2027-01-01-vm-literals/summary.py" "$out/prose-$start.csv"
done
date -u
uptime
