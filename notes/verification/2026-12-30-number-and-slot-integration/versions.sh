#!/usr/bin/env bash
set -euo pipefail
mkdir "${1:?new directory}"
d=$(realpath "$1")
mkdir "$d/combined"
git archive 4a6cb79024 | tar -xf - -C "$d/combined"
git diff --binary 3e1eda07ff^ 3e1eda07ff -- crates/yu-core | git -C "$d/combined" apply --no-index
git diff --binary c6c83abf63^ c6c83abf63 -- crates/yu-core | git -C "$d/combined" apply --no-index
git diff --binary 31703d690a^ 31703d690a -- crates/yu-core | git -C "$d/combined" apply --no-index
