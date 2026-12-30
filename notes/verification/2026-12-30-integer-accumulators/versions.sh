#!/usr/bin/env bash
set -euo pipefail
mkdir "${1:?new directory}"
d=$(realpath "$1")
mkdir "$d/wide"
git archive 7ef6aa501b | tar -xf - -C "$d/wide"
git diff --binary a26537e8a6^ a26537e8a6 -- crates/yu-core | git -C "$d/wide" apply --no-index
git diff --binary 1d7e327f60^ 1d7e327f60 -- crates/yu-core | git -C "$d/wide" apply --no-index
git diff --binary a2f3e6d80f^ a2f3e6d80f -- crates/yu-core | git -C "$d/wide" apply --no-index
git diff --binary a6ba7f156e^ a6ba7f156e -- crates/yu-core | git -C "$d/wide" apply --no-index
