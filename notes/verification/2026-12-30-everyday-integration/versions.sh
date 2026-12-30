#!/usr/bin/env bash
set -euo pipefail
mkdir "${1:?new directory}"
d=$(realpath "$1")
mkdir "$d/combined"
git archive 2b7cab3a4b | tar -xf - -C "$d/combined"
git diff --binary 0f06083c28^ 0f06083c28 -- crates/yu-core | git -C "$d/combined" apply --no-index
git diff --binary 8354ecee76^ 8354ecee76 -- crates/yu-core | git -C "$d/combined" apply --no-index
git diff --binary 23e6c15b5a^ 23e6c15b5a -- crates/yu-core lib/std/physics.yu | git -C "$d/combined" apply --no-index
git diff --binary 6a319fccb0^ 6a319fccb0 -- crates/yu-core | git -C "$d/combined" apply --no-index
git diff --binary ac880c6ea0^ ac880c6ea0 -- crates/yu-core | git -C "$d/combined" apply --no-index
git diff --binary 907696204f^ 907696204f -- crates/yu-core | git -C "$d/combined" apply --no-index
git diff --binary 7b9706e30f^ 7b9706e30f -- crates/yu-core | git -C "$d/combined" apply --no-index
