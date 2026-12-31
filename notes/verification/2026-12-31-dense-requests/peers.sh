#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
ordered=$here/../2026-12-31-ordered-stores
d=$(realpath "$1")
cp "$d/branches/cases"/every*.{yu,out} "$d/dense/cases/"
{
    sed '/^def paired/,$d' "$ordered/peers.py"
    cat "$here/peer.py"
    sed -n '/^engines =/,$p' "$ordered/peers.py"
} >"$d/dense/peers.py"
{
    cat "$here/peer.mjs"
    sed -n '/^let run/,$p' "$ordered/peer.mjs"
} >"$d/dense/peer.mjs"
