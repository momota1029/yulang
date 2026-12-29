# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-common-loop-writes/versions.sh" "${1:?new directory}")
cp -a "$w/tworuns" "$w/search"
git diff --binary ed6cddc6e2^ ed6cddc6e2 -- crates/yu-core/src | git -C "$w/search" apply --no-index
printf '%s\n' "$w"
