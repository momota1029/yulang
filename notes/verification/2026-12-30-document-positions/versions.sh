#!/usr/bin/env bash
set -euo pipefail
mkdir "${1:?new directory}"
d=$(realpath "$1")
mkdir "$d/base"
git archive 60fc771a14 | tar -xf - -C "$d/base"
cp -a "$d/base" "$d/plural"
git diff --binary 2a7af30da1^ 2a7af30da1 -- crates/yu-core | git -C "$d/plural" apply --no-index
