#!/usr/bin/env bash
set -euo pipefail
mkdir "${1:?new directory}"
d=$(realpath "$1")
mkdir "$d/combined"
git archive 4a6cb79024 | tar -xf - -C "$d/combined"
git diff --binary c247880d2d^ c247880d2d -- crates/yu-core | git -C "$d/combined" apply --no-index
git diff --binary c447c18b23^ c447c18b23 -- crates/yu-core | git -C "$d/combined" apply --no-index
git diff --binary 690ca71415^ 690ca71415 -- crates/yu-core | git -C "$d/combined" apply --no-index
