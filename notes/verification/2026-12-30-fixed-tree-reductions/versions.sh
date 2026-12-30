#!/usr/bin/env bash
set -euo pipefail
mkdir "${1:?new directory}"
d=$(realpath "$1")
mkdir "$d/base"
git archive 898c5e2e79 | tar -xf - -C "$d/base"
cp -a "$d/base" "$d/plan"
git diff --binary b5088ec930^ b5088ec930 -- crates/yu-core | git -C "$d/plan" apply --no-index
git diff --binary 42194afd98^ 42194afd98 -- crates/yu-core | git -C "$d/plan" apply --no-index
git diff --binary 2813a9e4d8^ 2813a9e4d8 -- crates/yu-core lib/std/stats/sliding.yu | git -C "$d/plan" apply --no-index
git diff --binary bbd38c1a9c^ bbd38c1a9c -- crates/yu-core | git -C "$d/plan" apply --no-index
git diff --binary ddd62e54bf^ ddd62e54bf -- crates/yu-core | git -C "$d/plan" apply --no-index
git diff --binary 0f06083c28^ 0f06083c28 -- crates/yu-core | git -C "$d/plan" apply --no-index
git diff --binary ac880c6ea0^ ac880c6ea0 -- crates/yu-core | git -C "$d/plan" apply --no-index
