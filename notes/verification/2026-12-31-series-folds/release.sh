#!/usr/bin/env bash
# cps_runtime now refers to SyntaxKind directly. Link exactly the parser
# used by the measured library (one copy in the clean replay target).
set -euo pipefail
here=$(realpath "$(dirname "$0")")
bin=$1
out=$2
shopt -s nullglob
syntax=("$bin"/build/yu-syntax/*/out/libyu_syntax-*.rlib "$bin"/deps/libyu_syntax-*.rlib)
if [[ -n ${YU_SYNTAX_RLIB:-} ]]; then syntax=("$YU_SYNTAX_RLIB"); fi
test "${#syntax[@]}" -eq 1
export YU_SYNTAX_RLIB=${syntax[0]}
sed 's/--extern "tempfile=/--extern "yu_syntax=$YU_SYNTAX_RLIB" --extern "tempfile=/' \
    "$here/../2026-12-31-jit-creation/release.sh" | bash -s -- "$bin" "$out"
