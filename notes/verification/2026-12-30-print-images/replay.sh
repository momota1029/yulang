# Set YUMARK_FONTS to the absolute font directory before running.
set -euo pipefail
: "${YUMARK_FONTS:?absolute font directory}"
v=$PWD/notes/verification
d=$v/2026-12-30-print-images
m=$v/2026-12-30-typesetting-costs
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
echo "$w"
bash "$m/build.sh" "$w" bytes
bash "$d/measure.sh" "$w" bytes
