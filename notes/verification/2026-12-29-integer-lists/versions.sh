# Keep the release compiler, numeric inputs and library fixed.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-recursive-windows/versions.sh" "${1:?new directory}")
cp -a "$w/window" "$w/ordinary"
git diff --binary fce3b8004d^ fce3b8004d -- crates/yu-core/src | git -C "$w/ordinary" apply --no-index
git diff --binary c4a2cbc34c^ c4a2cbc34c -- crates/yu-core/src | git -C "$w/ordinary" apply --no-index
cp -a "$w/ordinary" "$w/chunks"
git diff --binary b19f2d07ae^ b19f2d07ae -- crates/yu-core/src | git -C "$w/chunks" apply --no-index
printf '%s\n' "$w"
