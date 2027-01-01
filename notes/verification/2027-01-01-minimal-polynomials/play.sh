#!/usr/bin/env bash
# Retain the previous suite, including the millionth Fibonacci comparison driver.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
prev=$here/../2027-01-01-matrix-powers
sed -e "s|^here=.*|here=$prev|" \
    -e "/^cp .*powers/a python3 -B \"$here/inputs.py\" \"\$root\"\ncp \"\$root/extra/\"*.{yu,out} \"\$root/extra/compare/\"" \
    -e 's/files.length, 70/files.length, 88/' "$prev/play.sh" | bash
