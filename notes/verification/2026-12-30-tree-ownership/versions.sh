#!/usr/bin/env bash
set -euo pipefail
mkdir "${1:?new directory}"
d=$(realpath "$1")
mkdir "$d/private"
git archive 2b7cab3a4b | tar -xf - -C "$d/private"
git diff --binary 6e82759302^ 6e82759302 -- crates/yu-core | git -C "$d/private" apply --no-index
git diff --binary 8635ff87e7^ 8635ff87e7 -- crates/yu-core | git -C "$d/private" apply --no-index
git diff --binary c6d6f4f528^ c6d6f4f528 -- crates/yu-core lib/std/physics.yu | git -C "$d/private" apply --no-index
git diff --binary 29a658af12^ 29a658af12 -- crates/yu-core | git -C "$d/private" apply --no-index
git diff --binary afa39b316c^ afa39b316c -- crates/yu-core | git -C "$d/private" apply --no-index
git diff --binary 31ea65cb29^ 31ea65cb29 -- crates/yu-core | git -C "$d/private" apply --no-index
git diff --binary ab10e9c738^ ab10e9c738 -- crates/yu-core | git -C "$d/private" apply --no-index
git diff --binary c0551a693d^ c0551a693d -- crates/yu-core | git -C "$d/private" apply --no-index
git diff --binary 4c528fe33e^ 4c528fe33e -- crates/yu-core | git -C "$d/private" apply --no-index
# Reproduce the module order and test-only field formatting in the isolated build.
m=crates/yu-core/src/effect/nominal/syntax/script/cps/program
sed -i -e '/^mod rebuild;$/d' -e '/^mod results;$/i mod rebuild;' "$d/private/$m/machine.rs"
sed -i 's/^    rebuilt: usize,$/    rebuilt:usize,/' "$d/private/$m.rs"
