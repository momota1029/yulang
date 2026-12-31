#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
ordered=$here/../2026-12-31-ordered-stores
d=$(realpath "$1")
mkdir -p "$d/branches/cases"
cp "$d/effects/cases"/twice2.yu "$d/branches/cases/"
for v in base jit cold-base cold-jit; do ln -s "$d/run-$v" "$d/branches/run-$v"; done
python3 -B "$here/branches.py" "$d/branches" prepare
{
    sed '/^def paired/,$d' "$ordered/peers.py"
    cat "$here/branches_peer.py"
    sed -n '/^engines =/,$p' "$ordered/peers.py"
} >"$d/peers.py"
{
    cat "$here/branches.mjs"
    sed -n '/^let run/,$p' "$ordered/peer.mjs"
} >"$d/peer.mjs"
