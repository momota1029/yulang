set -euo pipefail
d=$(dirname "$(realpath "$0")")
v=$(dirname "$d")
root=$(realpath "${1:-$d}")
python3 -B "$v/2026-12-28-body-storage/report.py" "$root"
python3 -B "$v/2026-12-29-register-defaults/steady.py" "$root/repeat.csv"
PYTHONPATH="$v/2026-12-29-yumark-total" python3 -B - "$root" <<'PY'
from pathlib import Path
import sys
from joint import pooled, pages

root = Path(sys.argv[1])
pooled(root)
pages(root / "pages.csv")
PY
