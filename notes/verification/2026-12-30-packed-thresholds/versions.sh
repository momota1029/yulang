# Hold both the partition policy and the choice of vector loop fixed.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-selection-steps/versions.sh" "${1:?new directory}")
cp -a "$w/step" "$w/joint"
git diff --binary dda459f6ec^ dda459f6ec -- lib/std/stats/order.yu | git -C "$w/joint" apply --no-index
cp -a "$w/joint" "$w/cut"
git diff --binary 58520da4f1^ 58520da4f1 -- crates/yu-core/src | git -C "$w/cut" apply --no-index
printf '%s\n' "$w"
