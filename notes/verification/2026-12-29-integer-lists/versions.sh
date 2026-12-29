# Keep the release compiler, numeric inputs and library fixed.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-recursive-windows/versions.sh" "${1:?new directory}")
cp -a "$w/window" "$w/ordinary"
git diff --binary cb8553803c^ cb8553803c -- crates/yu-core/src | git -C "$w/ordinary" apply --no-index
git diff --binary edd4cc8966^ edd4cc8966 -- crates/yu-core/src | git -C "$w/ordinary" apply --no-index
cp -a "$w/ordinary" "$w/chunks"
git diff --binary a51911992f^ a51911992f -- crates/yu-core/src | git -C "$w/chunks" apply --no-index
printf '%s\n' "$w"
