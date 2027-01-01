#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
prev=$here/../2027-01-01-ordered-blocks
sed -e "s|^here=.*|here=$prev|" \
    -e "/^for group in repeat blocks/i python3 -B \"$here/inputs.py\" \"\$root/paths\"" \
    -e 's/^for group in repeat blocks;/for group in repeat blocks paths;/' \
    -e 's/length, 171/length, 199/' "$prev/play.sh" | bash
