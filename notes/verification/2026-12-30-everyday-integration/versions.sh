#!/usr/bin/env bash
set -euo pipefail
mkdir "${1:?new directory}"
d=$(realpath "$1")
mkdir "$d/combined"
git archive 2b7cab3a4b | tar -xf - -C "$d/combined"
git diff --binary 74e919ee47^ 74e919ee47 -- crates/yu-core | git -C "$d/combined" apply --no-index
git diff --binary 4ce2486f80^ 4ce2486f80 -- crates/yu-core | git -C "$d/combined" apply --no-index
git diff --binary a586912a3f^ a586912a3f -- crates/yu-core lib/std/physics.yu | git -C "$d/combined" apply --no-index
git diff --binary bcc3ec5f61^ bcc3ec5f61 -- crates/yu-core | git -C "$d/combined" apply --no-index
git diff --binary 2a6e2e898c^ 2a6e2e898c -- crates/yu-core | git -C "$d/combined" apply --no-index
git diff --binary 18594d2a2b^ 18594d2a2b -- crates/yu-core | git -C "$d/combined" apply --no-index
git diff --binary 73283407d8^ 73283407d8 -- crates/yu-core | git -C "$d/combined" apply --no-index
