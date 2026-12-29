# Run from a checkout with the implementation history. Supply a new directory.
set -euo pipefail
mkdir "${1:?new workspace}"
w=$(realpath "$1")
mkdir "$w/control"
git archive 98b8c068ee | tar -xf - -C "$w/control"
git diff --binary 18c700528e^ d7428a02ba -- crates/yu-core/{src,build,examples/math_pdf} \
    | git -C "$w/control" apply --no-index
git diff --binary 3e3ea6f938^ 3e3ea6f938 -- crates/yu-core/src \
    | git -C "$w/control" apply --no-index
cp -a "$w/control" "$w/stream"
git diff --binary 6a532c0b9f^ 6a532c0b9f -- lib/std/stats.yu \
    | git -C "$w/stream" apply --no-index
printf '%s\n' "$w"
