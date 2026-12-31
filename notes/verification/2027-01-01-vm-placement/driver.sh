#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
root=$(realpath "$1")
python3 -B "$here/order.py" "$root" 2>"$root/profile.out"
cat "$root/../inputs/cases/init.out" "$root/../inputs/paths/border.out" | cmp - "$root/profile.out"
wc -l "$root/full.txt"
bash "$here/link.sh" "$root" full both \
    -C link-arg=-Xlinker -C "link-arg=--symbol-ordering-file=$root/full.txt" \
    -C link-arg=-Xlinker -C link-arg=--no-warn-symbol-ordering
