# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-list-patterns/versions.sh" "${1:?new directory}")
cp -a "$w/heads" "$w/window"
git diff --binary 5ec249f2ac^ 5ec249f2ac -- crates/yu-core/src | git -C "$w/window" apply --no-index
printf '%s\n' "$w"
