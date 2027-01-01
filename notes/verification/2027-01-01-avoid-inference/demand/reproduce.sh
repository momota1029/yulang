#!/usr/bin/env bash
set -euo pipefail
scripts=$(cd "$(dirname "$0")"; pwd)
rev=e5ae8a40dc53dc2f31499eee5054c62e7bb681b7
mkdir "${1:?new directory outside the repository required}"
out=$(cd "$1"; pwd)
tmp=$(mktemp -d "$out/build-XXXXXXXX")
trap 'rm -r -- "$tmp"' EXIT
mkdir "$tmp/source"
git archive "$rev" | tar xf - -C "$tmp/source"
python3 -B "$scripts/instrument.py" "$tmp/source"
bash "$scripts/run.sh" "$out" "$tmp"
python3 -B "$scripts/read.py" "$out"
