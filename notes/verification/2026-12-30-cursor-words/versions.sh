# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-list-recursion/versions.sh" "${1:?new directory}")
cp -a "$w/buffers" "$w/streams"
git diff --binary 15ab52319e^ 15ab52319e -- crates/yu-core/src | git -C "$w/streams" apply --no-index
printf '%s\n' "$w"
