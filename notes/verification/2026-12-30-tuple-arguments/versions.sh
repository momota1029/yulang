# Include the inference update already present for the paired tree runs.
set -euo pipefail
mkdir "${1:?new directory}"
d=$(realpath "$1")
mkdir "$d/base"
git archive a39339bc58 | tar -xf - -C "$d/base"
git diff --binary 8981e7cd97^ 8728452724 -- crates/yu-core/src | git -C "$d/base" apply
cp -a "$d/base" "$d/combined"
git diff --binary 44ffbc7460^ 459fa88f02 -- crates/yu-core/src | git -C "$d/combined" apply
cp -a "$d/combined" "$d/plain"
git diff --binary 35b5780451^ 35b5780451 -- crates/yu-core/src | git -C "$d/plain" apply
