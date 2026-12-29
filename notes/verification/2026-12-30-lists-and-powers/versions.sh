set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-lists-and-integers/versions.sh" "${1:?new directory}")
cp -a "$w/blend" "$w/together"
git diff --binary df7abfb76b^ df7abfb76b -- crates/yu-core/src | git -C "$w/together" apply --no-index
git diff --binary cd12a6de3e^ cd12a6de3e -- crates/yu-core/src | git -C "$w/together" apply --no-index
git diff --binary 4cf1325f73^ 4cf1325f73 -- crates/yu-core/src | git -C "$w/together" apply --no-index
printf '%s\n' "$w"
