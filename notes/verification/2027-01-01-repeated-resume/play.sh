#!/usr/bin/env bash
# Run the same Wasm and Playground checks on all 178 earlier and 16 new inputs.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
wide=$here/../2027-01-01-wide-resume
prev=$here/../2027-01-01-matrix-powers
minimal=$here/../2027-01-01-minimal-polynomials
sed -e "s|^here=.*|here=$prev|" \
    -e "/^cp .*powers/a python3 -B \"$minimal/inputs.py\" \"\$root\"\ncp \"\$root/extra/\"*.{yu,out} \"\$root/extra/compare/\"\npython3 -B \"$wide/inputs.py\" \"\$root\"\ncp \"\$root/wide/\"* \"\$root/extra/compare/\"\npython3 -B \"$here/inputs.py\" \"\$root/repeat\"\nfor f in \"\$root/repeat/\"*; do cp \"\$f\" \"\$root/extra/compare/repeat-\${f##*/}\"; done" \
    -e 's/files.length, 70/files.length, 140/' \
    -e '/^console.log("million/a const wide = ordinary(readFileSync(__dirname + "/../large/million.yu", "utf8"));\nif (wide !== answer) throw Error("large continuation mismatch");\nconsole.log("million with shot, digits", wide.trim().length);' \
    "$prev/play.sh" | bash
