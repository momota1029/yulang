#!/usr/bin/env bash
set -euo pipefail
# CHECKOUT LEAN_BINARY EMPTY_OUTPUT
[[ $# = 3 ]]
repo=$(realpath "$1")
lean=$(realpath "$2")
mkdir -p "$3"
out=$(realpath "$3")
test -z "$(find "$out" -mindepth 1 -maxdepth 1 -print -quit)"
here="$repo/notes/design/i137-c664"
timeout 120s bash "$here/replay-recovery.sh" "$repo" "$lean" "$out/core" > "$out/recovery.txt"
tail -n 1 "$out/recovery.txt"
flags=(-j 1 --trust=0 -DwarningAsError=true)
export LEAN_PATH="$out/core/objects"
timeout 45s "$lean" "${flags[@]}" --root="$here" -o "$LEAN_PATH/RecoveryTransport664.olean" "$here/RecoveryTransport664.lean" > "$out/transport-audit.txt"
timeout 45s "$lean" "${flags[@]}" --root="$here" -o "$LEAN_PATH/CompareTransport664.olean" "$here/CompareTransport664.lean" | tee "$out/compare-audit.txt"
timeout 45s "$lean" "${flags[@]}" --root="$here" --run "$here/CompareRuntime664.lean" | tee "$out/compare-runtime.txt"
python3 - "$out" <<'PY'
from pathlib import Path
import re,sys
p=Path(sys.argv[1])
items=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(p/"compare-audit.txt").read_text(),re.M)
assert len(items)==5 and len({n for n,_ in items})==5
assert all({a.strip() for a in aa.split(',') if a.strip()} <= {'propext','Classical.choice','Quot.sound'} for _,aa in items)
checks=(p/"compare-runtime.txt").read_text().splitlines()
assert len(checks)==8 and all(c.startswith("PASS ") for c in checks)
print('C664 compare PASS: five strict statements, eight synthetic observer checks; no Rust')
PY
