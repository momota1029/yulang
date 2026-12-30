#!/usr/bin/env bash
set -euo pipefail
mkdir "${1:?new directory}"
d=$(realpath "$1")
mkdir "$d/combined"
git archive 7ef6aa501b | tar -xf - -C "$d/combined"
git diff --binary 3a4235b028^ 3a4235b028 -- crates/yu-core | git -C "$d/combined" apply --no-index
git diff --binary c0551a693d^ c0551a693d -- crates/yu-core | git -C "$d/combined" apply --no-index
git diff --binary 4c528fe33e^ 4c528fe33e -- crates/yu-core | git -C "$d/combined" apply --no-index
