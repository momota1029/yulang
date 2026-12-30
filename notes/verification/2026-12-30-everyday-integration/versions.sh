#!/usr/bin/env bash
set -euo pipefail
mkdir "${1:?new directory}"
d=$(realpath "$1")
mkdir "$d/combined"
git archive 2b7cab3a4b | tar -xf - -C "$d/combined"
git diff --binary aaa0949d64^ aaa0949d64 -- crates/yu-core | git -C "$d/combined" apply --no-index
git diff --binary d6f6cab76a^ d6f6cab76a -- crates/yu-core | git -C "$d/combined" apply --no-index
git diff --binary b27ce14ebf^ b27ce14ebf -- crates/yu-core lib/std/physics.yu | git -C "$d/combined" apply --no-index
git diff --binary ffd9038fa5^ ffd9038fa5 -- crates/yu-core | git -C "$d/combined" apply --no-index
git diff --binary 93c573ae0d^ 93c573ae0d -- crates/yu-core | git -C "$d/combined" apply --no-index
git diff --binary 720f44275e^ 720f44275e -- crates/yu-core | git -C "$d/combined" apply --no-index
git diff --binary 4248bceffb^ 4248bceffb -- crates/yu-core | git -C "$d/combined" apply --no-index
