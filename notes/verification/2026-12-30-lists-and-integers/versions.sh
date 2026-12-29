set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-quadratic-prefix/versions.sh" "${1:?new directory}")
cp -a "$w/prefix" "$w/terms"
git diff --binary 0918313d78^ 0918313d78 -- crates/yu-core/src | git -C "$w/terms" apply --no-index
cp -a "$w/terms" "$w/blend"
git diff --binary 83961f6585^ 83961f6585 -- crates/yu-core/src | git -C "$w/blend" apply --no-index
git diff --binary 8556a350df^ 8556a350df -- crates/yu-core/src | git -C "$w/blend" apply --no-index
printf '%s\n' "$w"
