# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-list-cursors/versions.sh" "${1:?new directory}")
cp -a "$w/cursors" "$w/split"
git diff --binary 4253833a80^ 4253833a80 -- crates/yu-core/src | git -C "$w/split" apply --no-index
printf '%s\n' "$w"
