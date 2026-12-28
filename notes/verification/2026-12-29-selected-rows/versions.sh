# Create untouched control, experimental and accepted source trees.
set -euo pipefail
v=$(realpath notes/verification)
d=$v/2026-12-29-selected-rows
w=$(bash "$v/2026-12-29-column-scans/prepare.sh" "${1:?new workspace}")
cp -a "$w/stream" "$w/threshold"
git -C "$w/threshold" apply --no-index "$d/threshold.patch"
cp -a "$w/stream" "$w/typed"
git diff --binary 21a8f1e7af^ 21a8f1e7af -- crates/yu-core/src \
    | git -C "$w/typed" apply --no-index
git diff --binary 21a8f1e7af^ 21a8f1e7af -- ':(glob)crates/yu-core/src/**/lanes/portable/tests.rs' \
    | git -C "$w/threshold" apply --no-index
printf '%s\n' "$w"
