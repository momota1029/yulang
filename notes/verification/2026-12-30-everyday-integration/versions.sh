#!/usr/bin/env bash
set -euo pipefail
mkdir "${1:?new directory}"
d=$(realpath "$1")
mkdir "$d/combined"
git archive 2b7cab3a4b | tar -xf - -C "$d/combined"
git diff --binary a00e862457^ a00e862457 -- crates/yu-core | git -C "$d/combined" apply --no-index
git diff --binary bc8f87a67c^ bc8f87a67c -- crates/yu-core | git -C "$d/combined" apply --no-index
git diff --binary f32afa6347^ f32afa6347 -- crates/yu-core lib/std/physics.yu | git -C "$d/combined" apply --no-index
git diff --binary ae3307c889^ ae3307c889 -- crates/yu-core | git -C "$d/combined" apply --no-index
git diff --binary a483cdc0e9^ a483cdc0e9 -- crates/yu-core | git -C "$d/combined" apply --no-index
git diff --binary 6a72f9368c^ 6a72f9368c -- crates/yu-core | git -C "$d/combined" apply --no-index
git diff --binary d9ba54722c^ d9ba54722c -- crates/yu-core | git -C "$d/combined" apply --no-index
