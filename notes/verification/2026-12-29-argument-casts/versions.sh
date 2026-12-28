# Restore both intermediate steps and the integrated change.
set -euo pipefail
v=$(realpath notes/verification)
d=$v/2026-12-29-argument-casts
w=$(bash "$v/2026-12-29-prefix-types/versions.sh" "${1:?new workspace}")
cp -a "$w/scoped" "$w/finish"
git diff --binary 3f48db17c8^ 3f48db17c8 -- crates/yu-core/src crates/yu-core/tests/cps_runtime/columns.rs \
    | git -C "$w/finish" apply --no-index
cp -a "$w/finish" "$w/chain"
git -C "$w/chain" apply --no-index "$d/chain.patch"
cp -a "$w/chain" "$w/move"
p=crates/yu-core/src/effect/nominal/syntax/script/cps/program/compile/consume.rs
cp "$w/scoped/$p" "$w/move/$p"
printf '%s\n' "$w"
