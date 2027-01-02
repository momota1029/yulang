#!/usr/bin/env bash
set -euo pipefail
P=$1
B=notes/verification/2027-01-02-inference-prefix
# Reuse the input sequence and the normalizations of the comparison before
# compression. All variants use the same release build apart from base.
python3 - "$B/check.sh" "$P/check-variants.sh" <<'PY'
from pathlib import Path
import sys
s = Path(sys.argv[1]).read_text()
for a, b in [
    ("guard verify delta", "plain shadow notify memo both"),
    ('binary="$P/bench/test"', '''binary="$P/bench/test"
    export YU_SIGNAL=$mode
    choice=delta
    if [[ $mode == shadow ]]; then choice=verify; fi'''),
    ("YU_CUT=$mode","YU_CUT=$choice"),
    ("guard.$name.decisions","plain.$name.decisions"),
]:
    assert a in s
    s = s.replace(a, b)
Path(sys.argv[2]).write_text(s)
PY
bash "$P/check-variants.sh" "$P"
(cd "$P" && sed 's/guard\./plain./' "$OLDPWD/$B/checks.txt" | grep '  ' | sha256sum --check)
for name in check focus extra rename report; do
    for m in plain shadow notify memo both; do
        awk '/^decision /{print $1,$3,$4} /^owners_check /{print $1,$3}' "$P/$m.$name.events" >"$P/$m.$name.reads"
        cmp "$P/plain.$name.reads" "$P/$m.$name.reads"
    done
    (cd "$P" && sha256sum "plain.$name.reads")
done
