# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-print-languages/versions.sh" "${1:?new directory}")
cp -a "$w/full" "$w/spans"
git diff --binary 7987067e76^ 7987067e76 -- lib/std/yumark/typeset.yu | git -C "$w/spans" apply --no-index
printf '%s\n' "$w"
