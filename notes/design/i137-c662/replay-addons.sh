#!/usr/bin/env bash
set -euo pipefail
# CHECKOUT LEAN_BINARY CHECKED_C662_OUTPUT CHECKED_C661_OUTPUT NEW_OUTPUT
[[ $# == 5 ]]
repo=$(realpath "$1")
lean=$(realpath "$2")
core=$(realpath "$3")
prior=$(realpath "$4")
mkdir -p "$5"
out=$(realpath "$5")
test -z "$(find "$out" -mindepth 1 -maxdepth 1 -print -quit)"
here="$repo/notes/design/i137-c662"
old="$repo/notes/design/i137-c661/fixtures"
mkdir "$out/objects"
cp -as "$core/objects/." "$out/objects/"
test -f "$prior/names/objects/NameSlots661.olean"
ln -sf "$prior/owner/objects/TerminalSeam661.olean" "$out/objects/TerminalSeam661.olean"
ln -s "$prior/names/objects/NameSlots661.olean" "$out/objects/NameSlots661.olean"
export LEAN_PATH="$out/objects"
flags=(--root="$here" -j 1 --trust=0 -DwarningAsError=true)
for m in SlotPrediction662 Counter662 BoundObserver662; do
  timeout 75s "$lean" "${flags[@]}" -o "$out/objects/$m.olean" "$here/$m.lean" \
    2>&1 | tee "$out/$m.log"
done
timeout 70s "$lean" "${flags[@]}" --run "$here/SlotRuntime662.lean" "$old" "$here/fixtures" \
  2>&1 | tee "$out/runtime.log"
timeout 70s "$lean" "${flags[@]}" --run "$here/BoundRuntime662.lean" "$old" \
  2>&1 | tee "$out/bound-runtime.log"
python3 - "$out" <<'PY'
from pathlib import Path
import re,sys
p=Path(sys.argv[1])
logs=["SlotPrediction662","Counter662","BoundObserver662"]
pattern=r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
axioms={}
for f in logs:
    for name, ax in re.findall(pattern, (p/f"{f}.log").read_text(), re.M):
        val={a.strip() for a in ax.split(",") if a.strip()}
        assert name not in axioms
        assert val <= {"propext","Classical.choice","Quot.sound"}, (name,val)
        axioms[name]=val
assert len(axioms)==15, len(axioms)
for name in ["runtime.log","bound-runtime.log"]:
    assert sum(x.startswith("PASS ") for x in (p/name).read_text().splitlines())==4
print("C662 addon PASS: fifteen audited declarations, eight runtime controls; not a Rust run")
PY
