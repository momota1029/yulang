#!/usr/bin/env bash
set -euo pipefail
mkdir "${1:?new directory}"
d=$(realpath "$1")
mkdir "$d/combined"
git archive 4a6cb79024 | tar -xf - -C "$d/combined"
git diff --binary a6ba7f156e^ a6ba7f156e -- crates/yu-core | git -C "$d/combined" apply --no-index
git diff --binary 6417762bd9^ 6417762bd9 -- crates/yu-core | git -C "$d/combined" apply --no-index
git diff --binary c3c76d8342^ c3c76d8342 -- crates/yu-core | git -C "$d/combined" apply --no-index
