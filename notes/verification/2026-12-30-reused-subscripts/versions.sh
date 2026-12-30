#!/usr/bin/env bash
set -euo pipefail
mkdir "${1:?new directory}"
d=$(realpath "$1")
mkdir "$d/base"
git archive 60fc771a14 | tar -xf - -C "$d/base"
cp -a "$d/base" "$d/indices"
git diff --binary fc9b076296^ fc9b076296 -- crates/yu-core | git -C "$d/indices" apply --no-index
git diff --binary ae6abc1ba9^ ae6abc1ba9 -- crates/yu-core | git -C "$d/indices" apply --no-index
