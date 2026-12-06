#!/usr/bin/env bash
set -euo pipefail
# CHECKOUT PINNED_YU_SYNTAX_SRC LEAN_BINARY EMPTY_OUTPUT
[[ $# = 4 ]]
repo=$(realpath "$1")
rust=$(realpath "$2")
lean=$(realpath "$3")
mkdir -p "$4"
out=$(realpath "$4")
test -z "$(find "$out" -mindepth 1 -maxdepth 1 -print -quit)"
e="$repo/notes/design/i137-c666"
f="$repo/notes/design/i134-c666"
timeout 200s bash "$e/replay-extents.sh" "$repo" "$rust" "$lean" "$out/extent" >"$out/prior-e.txt"
timeout 250s bash "$f/replay-flow.sh" "$repo" "$lean" "$out/flow" >"$out/prior-f.txt"
tail -1 "$out/prior-e.txt"
tail -1 "$out/prior-f.txt"
flags=(-j 1 --trust=0 -DwarningAsError=true)
export LEAN_PATH="$out/extent/objects"
timeout 45s "$lean" "${flags[@]}" --root="$e" -o "$LEAN_PATH/AuthoredItem666.olean" "$e/AuthoredItem666.lean" | tee "$out/item.txt"
timeout 45s "$lean" "${flags[@]}" --root="$e" --run "$e/AuthoredItemRuntime666.lean" "$repo/notes/design/i137-c661/fixtures/reserved-argument.yu" | tee "$out/item-runtime.txt"
export LEAN_PATH="$out/flow/objects"
timeout 45s "$lean" "${flags[@]}" --root="$f" -o "$LEAN_PATH/DecodeFlow666.olean" "$f/DecodeFlow666.lean" | tee "$out/flow.txt"
timeout 45s "$lean" "${flags[@]}" --root="$f" --run "$f/DecodeFlowRuntime666.lean" | tee "$out/flow-runtime.txt"
python3 - "$out" <<'PY'
import re,sys
from pathlib import Path
p=Path(sys.argv[1]); seen=set()
for n,w in [('item',2),('flow',8)]:
    a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(p/(n+'.txt')).read_text(),re.M)
    assert len(a)==w
    for k,v in a:
        assert k not in seen and {x.strip() for x in v.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'}
        seen.add(k)
for n in ('item-runtime','flow-runtime'):
    a=(p/(n+'.txt')).read_text().splitlines()
    assert len(a)==6 and all(x.startswith('PASS ') for x in a)
print('C666 certificates PASS: ten additional strict declarations and twelve controls; no fresh Rust or final I-134 freeze')
PY
