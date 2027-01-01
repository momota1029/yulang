set -euo pipefail
M=notes/verification/2026-12-31-main-inference
tmp=$1
cmp "$tmp/control.check" "$tmp/final.check"
for suite in all joint shared walk chains slice products residual layouts cross width heads mixed spines interleave matched local; do
    echo "$suite"
    cmp "$tmp/control.$suite" "$tmp/final.$suite"
    python3 -B "$M/compare_reports.py" "$tmp/control.$suite" "$tmp/final.$suite"
done
