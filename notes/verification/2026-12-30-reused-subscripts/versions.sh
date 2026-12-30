#!/usr/bin/env bash
set -euo pipefail
mkdir "${1:?new directory}"
d=$(realpath "$1")
mkdir "$d/base"
git archive 60fc771a14 | tar -xf - -C "$d/base"
cp -a "$d/base" "$d/indices"
git diff --binary 42194afd98^ 42194afd98 -- crates/yu-core | git -C "$d/indices" apply --no-index
git diff --binary ddd62e54bf^ ddd62e54bf -- crates/yu-core | git -C "$d/indices" apply --no-index
