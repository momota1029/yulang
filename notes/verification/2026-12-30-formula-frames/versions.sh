# Start from the exact checkout used for the first-print study.
set -euo pipefail
w=$(realpath -m "${1:?new directory}")
mkdir "$w"
mkdir "$w/input"
git archive 1bb8792f68e00d509c035357e284f9ea52e77416 | tar -xf - -C "$w/input"
cp -a "$w/input" "$w/shape"
git diff --binary 6224ec5ca8^ 6224ec5ca8 -- lib/std/yumark/typeset.yu | git -C "$w/shape" apply --no-index
printf '%s\n' "$w"
