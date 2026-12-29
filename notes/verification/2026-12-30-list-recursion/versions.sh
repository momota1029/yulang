# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-countdown-split/versions.sh" "${1:?new directory}")
cp -a "$w/split" "$w/buffers"
git diff --binary f768515a38^ f768515a38 -- crates/yu-core/src | git -C "$w/buffers" apply --no-index
printf '%s\n' "$w"
