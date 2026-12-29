# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-reuse-integers/versions.sh" "${1:?new directory}")
cp -a "$w/reuse135" "$w/power"
git diff --binary 9f3649e94c^ 9f3649e94c -- crates/yu-core/src | git -C "$w/power" apply --no-index
printf '%s\n' "$w"
