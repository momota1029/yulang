set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-fence-choices/versions.sh" "${1:?new directory}")
cp -a "$w/fences" "$w/indexed"
d=$(cd "$(dirname "$0")" && pwd)
(cd "$w/indexed" && python3 -B "$d/expand.py")
printf '%s\n' "$w"
