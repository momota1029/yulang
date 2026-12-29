set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-lists-and-integers/versions.sh" "${1:?new directory}")
cp -a "$w/blend" "$w/together"
git diff --binary 633a78d408^ 633a78d408 -- crates/yu-core/src | git -C "$w/together" apply --no-index
git diff --binary aeff75aaa9^ aeff75aaa9 -- crates/yu-core/src | git -C "$w/together" apply --no-index
git diff --binary 9d6564d405^ 9d6564d405 -- crates/yu-core/src | git -C "$w/together" apply --no-index
printf '%s\n' "$w"
