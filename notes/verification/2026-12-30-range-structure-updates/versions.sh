#!/usr/bin/env bash
set -euo pipefail
mkdir "${1:?new directory}"
d=$(realpath "$1")
mkdir "$d/rows"
git archive 7ef6aa501b | tar -xf - -C "$d/rows"
git diff --binary a26537e8a6^ a26537e8a6 -- crates/yu-core | git -C "$d/rows" apply --no-index
git diff --binary 1d7e327f60^ 1d7e327f60 -- crates/yu-core | git -C "$d/rows" apply --no-index
git diff --binary a2f3e6d80f^ a2f3e6d80f -- crates/yu-core | git -C "$d/rows" apply --no-index
git diff --binary c30ed0e2db^ c30ed0e2db -- crates/yu-core | git -C "$d/rows" apply --no-index
