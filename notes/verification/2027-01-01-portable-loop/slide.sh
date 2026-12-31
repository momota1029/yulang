#!/usr/bin/env bash
# Linux x86-64, rust-lld. Link the same timing driver and the same release library.
# Usage: bash slide.sh <notes/verification> <release> <new-output> <padding> [page]
set -euo pipefail
ORIGINAL=$(realpath "$1/2026-12-30-map-and-text")
export ORIGINAL
bin=$(realpath "$2")
out=$(realpath -m "$3")
pad=$4
[[ ! -e "$out" && "$pad" =~ ^[1-9][0-9]{0,5}$ ]]
d=$(mktemp -d "$(dirname "$out")/shift.XXXXXXXX")
trap 'rm -r -- "$d"' EXIT
export SHIFT=$d/slide.ld
# A single dependency's page-aligned input otherwise rounds up the whole .rodata.
input='.aligned_input : { *(.rodata.ecp_nistz256_precomputed) }'
if [[ ${5:-} == page ]]; then
    (( pad % 4096 == 0 ))
    input=''
fi
cat >"$SHIFT" <<EOF
SECTIONS {
  $input
  .layout_pad : { BYTE(0); . += ($pad - 1); }
} INSERT BEFORE .rodata;
EOF
sed -e 's/^here=.*/here=$ORIGINAL/' \
    -e 's/^rustc /rustc -C "link-arg=-Wl,-T,$SHIFT" /' \
    "$ORIGINAL/link.sh" >"$d/link.sh"
bash "$d/link.sh" "$bin" "$out"
