#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
proof=$(mktemp --suffix=.lean)
trap 'rm -f -- "$proof"' EXIT
{
    echo 'import Yulang.JumpOperand'
    cat "$here/../2027-01-02-slot-lifetime/BitStore.lean"
    cat "$here/TextGuard.lean"
} > "$proof"
cd "$here/../../../lean"
lake env lean --trust=0 -DwarningAsError=true "$proof"
