#!/usr/bin/env bash
# Run from the repository root, including when main has moved.
set -euo pipefail
mkdir "${1:?new directory}"
d=$(realpath "$1")
for label in base after; do
    mkdir "$d/$label"
    git archive 17be96f866 | tar -xf - -C "$d/$label"
done
git diff --binary 3ae8227e34^ 3ae8227e34 -- crates/yu-core/src |
    git -C "$d/after" apply --no-index
cp -a "$d/after" "$d/unroll"
git diff --binary 5abb1b7390^ 5abb1b7390 -- '*/lanes/portable.rs' |
    git -C "$d/unroll" apply --no-index
mkdir "$d/latest"
git archive 5abb1b7390 | tar -xf - -C "$d/latest"
