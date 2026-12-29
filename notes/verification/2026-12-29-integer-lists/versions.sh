# Keep the release compiler, numeric inputs and library fixed.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-recursive-windows/versions.sh" "${1:?new directory}")
cp -a "$w/window" "$w/ordinary"
git diff --binary 44d8207a82^ 44d8207a82 -- crates/yu-core/src | git -C "$w/ordinary" apply --no-index
git diff --binary c93da87376^ c93da87376 -- crates/yu-core/src | git -C "$w/ordinary" apply --no-index
cp -a "$w/ordinary" "$w/chunks"
git diff --binary e4868354b8^ e4868354b8 -- crates/yu-core/src | git -C "$w/chunks" apply --no-index
printf '%s\n' "$w"
