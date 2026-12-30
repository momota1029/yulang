#!/usr/bin/env bash
set -euo pipefail
mkdir "${1:?new directory}"
d=$(realpath "$1")
mkdir "$d/sums"
git archive 7ef6aa501b | tar -xf - -C "$d/sums"
git diff --binary a26537e8a6^ a26537e8a6 -- crates/yu-core | git -C "$d/sums" apply --no-index
git diff --binary 1d7e327f60^ 1d7e327f60 -- crates/yu-core | git -C "$d/sums" apply --no-index
git diff --binary a2f3e6d80f^ a2f3e6d80f -- crates/yu-core | git -C "$d/sums" apply --no-index
git diff --binary 2ba7822c40^ 2ba7822c40 -- crates/yu-core | git -C "$d/sums" apply --no-index
