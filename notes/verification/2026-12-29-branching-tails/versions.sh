# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-word-counts/versions.sh" "${1:?new directory}")
cp -a "$w/maps" "$w/cycles"
git diff --binary 6d841d26c8^ 6d841d26c8 -- crates/yu-core/src | git -C "$w/cycles" apply --no-index
printf '%s\n' "$w"
