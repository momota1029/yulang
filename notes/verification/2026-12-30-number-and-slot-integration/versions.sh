#!/usr/bin/env bash
set -euo pipefail
mkdir "${1:?new directory}"
d=$(realpath "$1")
mkdir "$d/combined"
git archive 4a6cb79024 | tar -xf - -C "$d/combined"
git diff --binary e789a0e6ec^ e789a0e6ec -- crates/yu-core | git -C "$d/combined" apply --no-index
git diff --binary 2ba7822c40^ 2ba7822c40 -- crates/yu-core | git -C "$d/combined" apply --no-index
git diff --binary c30ed0e2db^ c30ed0e2db -- crates/yu-core | git -C "$d/combined" apply --no-index
