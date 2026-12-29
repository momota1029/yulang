set -euo pipefail
exe=$(realpath "$1")
file=$(realpath "$2")
dest=$3
mkdir "$dest"
dest=$(realpath "$dest")
export YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
cd "$(dirname "$file")"
for n in 1 2 3; do
    perf record -q -m 128 -e cpu-clock:u -F 2603 -o "$dest/$n.data" -- "$exe" "$(basename "$file")" -o "$dest/out.pdf"
    if ((n==1)); then cp "$dest/out.pdf" "$dest/original.pdf"; else cmp "$dest/out.pdf" "$dest/original.pdf"; fi
    perf report --no-children --stdio -i "$dest/$n.data" --sort symbol --percent-limit 0.2 --no-call-graph >"$dest/$n.report"
done
python3 -B - "$dest" <<'PY'
from pathlib import Path
import re, sys
from collections import defaultdict
rows = defaultdict(float)
for f in Path(sys.argv[1]).glob("*.report"):
    for line in f.read_text().splitlines():
        m=re.match(r"^\s*([\d.]+)%\s+\[.\]\s+(.*)",line)
        if m:
            name = re.split(r"\s{3,}", m[2].strip())[0].replace("yu_core::effect::nominal::syntax::", "")
            rows[name] += float(m[1])/3
for k in sorted(rows, key=rows.get, reverse=True)[:40]:
    print(f"{rows[k]:6.2f} {k[:162]}")
PY
