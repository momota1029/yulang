set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-glyph-steps/versions.sh" "${1:?new directory}")
cp -a "$w/draw" "$w/sites"
python3 -B "$v/2026-12-30-print-compiler/sites.py" "$w/sites"
python3 -B "$v/2026-12-30-print-call-sites/classify.py" "$w/sites"
printf '%s\n' "$w"
