#!/usr/bin/env bash
set -euo pipefail
mkdir "${1:?new directory}"
d=$(realpath "$1")
mkdir "$d/base"
git archive 60fc771a14 | tar -xf - -C "$d/base"
cp -a "$d/base" "$d/owned"
git diff --binary bbd38c1a9c^ bbd38c1a9c -- crates/yu-core | git -C "$d/owned" apply --no-index
git diff --binary d6f6cab76a^ d6f6cab76a -- crates/yu-core | git -C "$d/owned" apply --no-index
