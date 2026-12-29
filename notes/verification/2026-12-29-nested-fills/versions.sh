# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-common-loop-writes/versions.sh" "${1:?new directory}")
cp -a "$w/store" "$w/fills"
git diff --binary 37833ae3b0^ 37833ae3b0 -- crates/yu-core/src | git -C "$w/fills" apply --no-index
printf '%s\n' "$w"
