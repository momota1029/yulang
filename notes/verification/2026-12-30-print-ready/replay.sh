set -euo pipefail
ulimit -s 65536
v=$PWD/notes/verification
m=$v/2026-12-30-typesetting-costs
r=$v/2026-12-30-render-builds
d=$v/2026-12-30-print-ready
w=$(bash "$r/versions.sh" "$(mktemp -d)/work")
echo "$w"
bash "$m/build.sh" "$w" main2 full
bash "$d/build.sh" "$w/main2-plain" "$w/base"
bash "$d/build.sh" "$w/full-plain" "$w/current" --cfg print_cache
python3 -B - "$m/pages.py" "$w/articles" <<'PY'
from pathlib import Path
from runpy import run_path
import sys
root = Path(sys.argv[2])
root.mkdir()
run_path(sys.argv[1])["sources"](root)
PY
taskset -c 2 python3 -B "$d/measure.py" "$w/ready" "$w/articles" \
    "$w/base" "$w/current" 12 all >"$w/ready.csv"
python3 -B "$d/measure.py" "$w/ready.csv"
