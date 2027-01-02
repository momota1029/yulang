#!/usr/bin/env bash
set -euo pipefail
P=$1
B=notes/verification/2027-01-02-inference-prefix
# The old script supplies the identical inputs, normalizations and comparisons.
python3 - "$B/check.sh" "$P/check-variants.sh" <<'PY'
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
for a,b in [
    ("guard verify delta","before after verify"),
    ('binary="$P/bench/test"','''binary="$P/bench/$mode"
    choice=delta
    if [[ $mode == verify ]]; then binary="$P/bench/after"; choice=verify; fi'''),
    ("YU_CUT=$mode","YU_CUT=$choice"),
    ("guard.$name.decisions","before.$name.decisions"),
]:
    assert a in s
    s=s.replace(a,b)
Path(sys.argv[2]).write_text(s)
PY
bash "$P/check-variants.sh" "$P"
(cd "$P" && sed 's/guard\./before./' "$OLDPWD/$B/checks.txt" | grep '  ' | sha256sum --check)
files=(examples/{stats/stationarity,stats/regression,bioc/pcatools}.yu)
for mode in before after; do
    YU_CUT=audit YU_CUT_LOG=1 timeout 120 "$P/bench/$mode" --focus "${files[@]}" "${files[@]}" >"$P/$mode.audit" 2>"$P/$mode.audit.events"
    cmp "$P/base.focus" "$P/$mode.audit"
    grep -E '^(case|cut|job|safe|done)( |$)' "$P/$mode.audit.events" >"$P/$mode.audit.jobs"
done
cmp "$P/before.audit.jobs" "$P/after.audit.jobs"
(cd "$P" && sha256sum before.audit.jobs)
