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
here="$repo/notes/design/i137-c665"
timeout 180s bash "$here/replay.sh" "$repo" "$rust" "$lean" "$out/base" > "$out/base-replay.txt"
tail -n 1 "$out/base-replay.txt"
export LEAN_PATH="$out/base/objects"
flags=(-j 1 --trust=0 -DwarningAsError=true)
for name in RecoveryOrdinal665 FrameScan665 GroupCompare665; do
  timeout 75s "$lean" "${flags[@]}" --root="$here" -o "$LEAN_PATH/$name.olean" "$here/$name.lean" | tee "$out/$name.txt"
done
timeout 75s "$lean" "${flags[@]}" --root="$here" --run "$here/FrameRuntime665.lean" | tee "$out/runtime.txt"
python3 - "$out" <<'PY'
from pathlib import Path
import re,sys
d=Path(sys.argv[1])
seen=set()
for n,m in [('RecoveryOrdinal665',6),('FrameScan665',15),('GroupCompare665',2)]:
    a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(d/(n+'.txt')).read_text(),re.M)
    assert len(a)==m
    for k,v in a:
        assert k not in seen and {x.strip() for x in v.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'}
        seen.add(k)
r=(d/'runtime.txt').read_text().splitlines()
assert len(r)==6 and all(x.startswith('PASS ') for x in r)
print('C665 frame PASS: 23 additional strict declarations and six scope-limited runtime comparisons, no Rust')
PY
