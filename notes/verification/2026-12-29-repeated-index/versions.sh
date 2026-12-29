# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-merge-cursors/versions.sh" "${1:?new directory}")
cp -a "$w/limit" "$w/shared"
git diff --binary 194971a39a^ 194971a39a -- crates/yu-core/src | git -C "$w/shared" apply --no-index
printf '%s\n' "$w"
