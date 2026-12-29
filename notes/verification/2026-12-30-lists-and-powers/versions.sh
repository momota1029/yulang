set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-lists-and-integers/versions.sh" "${1:?new directory}")
cp -a "$w/blend" "$w/together"
git diff --binary ef4344be3b^ ef4344be3b -- crates/yu-core/src | git -C "$w/together" apply --no-index
git diff --binary 1c5e49811d^ 1c5e49811d -- crates/yu-core/src | git -C "$w/together" apply --no-index
git diff --binary d6ecec6f3f^ d6ecec6f3f -- crates/yu-core/src | git -C "$w/together" apply --no-index
printf '%s\n' "$w"
