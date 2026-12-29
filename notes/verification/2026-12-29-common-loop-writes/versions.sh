# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-two-runs/versions.sh" "${1:?new directory}")
cp -a "$w/shared" "$w/store"
git diff --binary 647727eb96^ 647727eb96 -- crates/yu-core/src | git -C "$w/store" apply --no-index
printf '%s\n' "$w"
