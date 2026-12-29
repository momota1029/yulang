# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-two-runs/versions.sh" "${1:?new directory}")
cp -a "$w/tworuns" "$w/maps"
git diff --binary 1eea28d644^ 1eea28d644 -- crates/yu-core/src | git -C "$w/maps" apply --no-index
printf '%s\n' "$w"
