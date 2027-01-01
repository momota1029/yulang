#!/usr/bin/env bash
# Retain all 142 previous comparisons. Run both large decimal checks
# through ordinary Wasm registers so observation does not force packets.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
prev=$here/../2027-01-01-matrix-powers
minimal=$here/../2027-01-01-minimal-polynomials
sed -e "s|^here=.*|here=$prev|" \
    -e "/^cp .*powers/a python3 -B \"$minimal/inputs.py\" \"\$root\"\ncp \"\$root/extra/\"*.{yu,out} \"\$root/extra/compare/\"\npython3 -B \"$here/inputs.py\" \"\$root\"\ncp \"\$root/wide/\"* \"\$root/extra/compare/\"" \
    -e 's/files.length, 70/files.length, 124/' \
    -e '/^console.log("million/a const wide = ordinary(readFileSync(__dirname + "/../large/million.yu", "utf8"));\nif (wide !== answer) throw Error("large continuation mismatch");\nconsole.log("million with shot, digits", wide.trim().length);' \
    "$prev/play.sh" | bash
