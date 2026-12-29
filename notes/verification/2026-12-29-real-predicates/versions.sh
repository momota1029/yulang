# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-range-calls/versions.sh" "${1:?new directory}")
cp -a "$w/batch" "$w/local"
git diff --binary 0d6d6e306c^ 0d6d6e306c -- crates/yu-core/src | git -C "$w/local" apply --no-index
printf '%s\n' "$w"
