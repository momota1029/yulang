# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-first-match/versions.sh" "${1:?new directory}")
cp -a "$w/search" "$w/guards"
git diff --binary 8f9862d51b^ 8f9862d51b -- crates/yu-core/src | git -C "$w/guards" apply --no-index
printf '%s\n' "$w"
