set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-lists-and-integers/versions.sh" "${1:?new directory}")
cp -a "$w/blend" "$w/together"
git diff --binary f768515a38^ f768515a38 -- crates/yu-core/src | git -C "$w/together" apply --no-index
git diff --binary 424c3795d5^ 424c3795d5 -- crates/yu-core/src | git -C "$w/together" apply --no-index
git diff --binary 1d614be806^ 1d614be806 -- crates/yu-core/src | git -C "$w/together" apply --no-index
printf '%s\n' "$w"
