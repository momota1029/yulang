# Keep the release compiler, numeric inputs and library fixed.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-recursive-windows/versions.sh" "${1:?new directory}")
cp -a "$w/window" "$w/ordinary"
git diff --binary 6d841d26c8^ 6d841d26c8 -- crates/yu-core/src | git -C "$w/ordinary" apply --no-index
git diff --binary dbde240691^ dbde240691 -- crates/yu-core/src | git -C "$w/ordinary" apply --no-index
cp -a "$w/ordinary" "$w/chunks"
git diff --binary 76d57922b0^ 76d57922b0 -- crates/yu-core/src | git -C "$w/chunks" apply --no-index
printf '%s\n' "$w"
