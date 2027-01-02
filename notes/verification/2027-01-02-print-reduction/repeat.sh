#!/usr/bin/env bash
# Repeat only the 32-equation case after the concurrent compilation and checks.
set -euo pipefail
d=$(realpath "$1")
out=$(realpath "$2")
v=notes/verification
export CPU=${CPU:-8}
unset YUAMI_STANDARD_HEADERS YULANG_CACHE YUAMI_CACHE YUMARK_FONTS YUMARK_BODY_FONTS
date -u
uptime
sed -e 's/if tag == "repeat":/if tag == "again":/' \
    -e 's/for trial in range(6):/for trial in range(4):/' \
    -e 's/for case in \["paper", "math"\]:/for case in ["math"]:/' "$v/2027-01-02-bundled-print/measure.py" |
    timeout 40 python3 -B - "$d" time again > "$out/again.csv"
for start in before after;do
    end=before
    if [[ "$start" == before ]];then end=after;fi
    sed '/^    with ExitStack() as stack:/i\    if case != "math": continue
        s/range(trials + 1)/range(161)/' "$v/2027-01-02-selection-reads/process.py" |
        timeout 80 taskset -c "$CPU" python3 -B - "$d" "$start" "$end" > "$out/math-$start.csv"
    test "$(wc -l < "$out/math-$start.csv")" -eq 323
done
python3 -B "$v/2027-01-01-vm-literals/summary.py" "$out"/{again,math-before,math-after}.csv
date -u
uptime
