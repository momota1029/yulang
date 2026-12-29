# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-selected-sums/versions.sh" "${1:?new directory}")
cp -a "$w/fused" "$w/choice"
git diff --binary ece7954253^ ece7954253 -- crates/yu-core/src | git -C "$w/choice" apply --no-index
printf '%s\n' "$w"
