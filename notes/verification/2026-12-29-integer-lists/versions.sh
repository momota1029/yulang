# Keep the release compiler, numeric inputs and library fixed.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-recursive-windows/versions.sh" "${1:?new directory}")
cp -a "$w/window" "$w/ordinary"
git diff --binary b0bbc5e103^ b0bbc5e103 -- crates/yu-core/src | git -C "$w/ordinary" apply --no-index
git diff --binary 8f61e4f08c^ 8f61e4f08c -- crates/yu-core/src | git -C "$w/ordinary" apply --no-index
cp -a "$w/ordinary" "$w/chunks"
git diff --binary e22089a415^ e22089a415 -- crates/yu-core/src | git -C "$w/chunks" apply --no-index
printf '%s\n' "$w"
