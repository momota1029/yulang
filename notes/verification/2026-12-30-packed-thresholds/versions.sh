# Hold both the partition policy and the choice of vector loop fixed.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-selection-steps/versions.sh" "${1:?new directory}")
cp -a "$w/step" "$w/joint"
git diff --binary 01815d7890^ 01815d7890 -- lib/std/stats/order.yu | git -C "$w/joint" apply --no-index
cp -a "$w/joint" "$w/cut"
git diff --binary 68c14b0441^ 68c14b0441 -- crates/yu-core/src | git -C "$w/cut" apply --no-index
printf '%s\n' "$w"
