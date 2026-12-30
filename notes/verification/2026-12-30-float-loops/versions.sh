#!/usr/bin/env bash
set -euo pipefail
d=$1
mkdir "$d" "$d/base"
git archive c16cc72c7f | tar -xf - -C "$d/base"
cp -a "$d/base" "$d/native"
git diff --binary b5088ec930^ b5088ec930 -- crates/yu-core | git -C "$d/native" apply
cp -a "$d/native" "$d/bits"
python3 -B notes/verification/2026-12-30-float-methods/hex.py "$d/bits"
