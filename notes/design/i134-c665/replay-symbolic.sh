#!/usr/bin/env bash
set -euo pipefail
# CHECKOUT PINNED_YU_SYNTAX_SRC LEAN_BINARY EMPTY_OUTPUT
[[ $# == 4 ]]
repo=$(realpath "$1")
rust=$(realpath "$2")
lean=$(realpath "$3")
mkdir -p "$4"
out=$(realpath "$4")
test -z "$(find "$out" -mindepth 1 -maxdepth 1 -print -quit)"
p="$repo/notes/design/i134-c665"
q="$repo/notes/design/i137-c665"
timeout 360s bash "$q/replay-compose.sh" "$repo" "$rust" "$lean" "$out/compose" > "$out/prior.txt"
tail -n 1 "$out/prior.txt"
export LEAN_PATH="$out/compose/frame/base/objects"
f=(-j 1 --trust=0 -DwarningAsError=true)
for m in SymbolicReceipt665 OperationReceipt665; do
 timeout 75s "$lean" "${f[@]}" --root="$p" -o "$LEAN_PATH/$m.olean" "$p/$m.lean" | tee "$out/$m.txt"
done
for m in SymbolicRuntime665 OperationRuntime665; do
 timeout 75s "$lean" "${f[@]}" --root="$p" --run "$p/$m.lean" | tee "$out/$m.txt"
done
python3 - "$out" <<'PY'
import re,sys
from pathlib import Path
o=Path(sys.argv[1]); seen=set()
for m,n in [('SymbolicReceipt665',5),('OperationReceipt665',6)]:
    a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(o/(m+'.txt')).read_text(),re.M)
    assert len(a)==n
    for k,v in a:
        assert k not in seen and {s.strip() for s in v.split(',') if s.strip()} <= {'propext','Classical.choice','Quot.sound'}
        seen.add(k)
for m in ('SymbolicRuntime665','OperationRuntime665'):
    a=(o/(m+'.txt')).read_text().splitlines()
    assert len(a)==4 and all(x.startswith('PASS ') for x in a)
print('C665 symbolic PASS: 11 new strict declarations and eight runtime checks; no final I-134 freeze')
PY
