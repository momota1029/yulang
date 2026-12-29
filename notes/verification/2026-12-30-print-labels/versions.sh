# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-article-calls/versions.sh" "${1:?new directory}")
cp -a "$w/article" "$w/labels"
git diff --binary b8bd2f32ee^ b8bd2f32ee -- lib/std/yumark/typeset.yu | git -C "$w/labels" apply --no-index
printf '%s\n' "$w"
