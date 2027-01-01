#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
prev=$here/../2027-01-01-ordered-blocks
sed -e "s|^here=.*|here=$prev|" \
    -e "/^for group in repeat blocks/i python3 -B \"$here/../2027-01-01-tropical-folds/inputs.py\" \"\$root/paths\"" \
    -e "/^for group in repeat blocks/i python3 -B \"$here/../2027-01-01-rig-actions/inputs.py\" \"\$root/bools\"" \
    -e "/^for group in repeat blocks/i python3 -B \"$here/inputs.py\" \"\$root/finite\"" \
    -e 's/^for group in repeat blocks;/for group in repeat blocks paths bools finite;/' \
    -e 's/length, 171/length, 386/' "$prev/play.sh" | bash
