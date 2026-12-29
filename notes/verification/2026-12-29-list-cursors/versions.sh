# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-empty-literals/versions.sh" "${1:?new directory}")
cp -a "$w/empty" "$w/cursors"
git diff --binary f5257b7fa2^ f5257b7fa2 -- crates/yu-core/src | git -C "$w/cursors" apply --no-index
printf '%s\n' "$w"
