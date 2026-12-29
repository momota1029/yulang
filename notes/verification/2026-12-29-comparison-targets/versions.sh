# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-loop-comparisons/versions.sh" "${1:?new directory}")
cp -a "$w/guards" "$w/targets"
git diff --binary 480418a621^ 480418a621 -- crates/yu-core/src | git -C "$w/targets" apply --no-index
printf '%s\n' "$w"
