set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-scalar-images/versions.sh" "${1:?new directory}")
cp -a "$w/scalars" "$w/sites"
git diff --binary 150e717409^ 150e717409 -- lib/std/yumark/typeset.yu | git -C "$w/sites" apply --no-index
python3 -B "$v/2026-12-30-print-compiler/sites.py" "$w/sites"
python3 -B "$v/2026-12-30-print-breakdown/measure.py" "$w/sites"
printf '%s\n' "$w"
