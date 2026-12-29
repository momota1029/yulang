set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-lists-and-integers/versions.sh" "${1:?new directory}")
cp -a "$w/blend" "$w/together"
git diff --binary 22fab0429f^ 22fab0429f -- crates/yu-core/src | git -C "$w/together" apply --no-index
git diff --binary 15ab52319e^ 15ab52319e -- crates/yu-core/src | git -C "$w/together" apply --no-index
git diff --binary bb036691da^ bb036691da -- crates/yu-core/src | git -C "$w/together" apply --no-index
printf '%s\n' "$w"
