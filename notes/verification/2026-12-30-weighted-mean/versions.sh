#!/usr/bin/env bash
set -euo pipefail
mkdir "${1:?new directory}"
d=$(realpath "$1")
mkdir "$d/base"
git archive 60fc771a14 | tar -xf - -C "$d/base"
cp -a "$d/base" "$d/state"
git diff --binary 2813a9e4d8^ 2813a9e4d8 -- crates/yu-core lib/std/stats/sliding.yu | git -C "$d/state" apply --no-index
