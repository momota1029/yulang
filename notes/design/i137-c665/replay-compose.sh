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
other="$repo/notes/design/i134-c665"
kernel="$repo/lean/Yulang/Effects.lean"
test "$(git hash-object -- "$kernel")" = 4267387626b11cbfc096a72ba476c4a819cfb670
echo 'PASS exact existing standalone scoped effect kernel, no edits'
timeout 240s bash "$here/replay-frame.sh" "$repo" "$rust" "$lean" "$out/frame" > "$out/prior.txt"
tail -n 1 "$out/prior.txt"
export LEAN_PATH="$out/frame/base/objects"
f=(-j 1 --trust=0 -DwarningAsError=true)
timeout 65s "$lean" "${f[@]}" --root="$repo/lean" -o "$LEAN_PATH/Yulang/Effects.olean" "$kernel"
timeout 65s "$lean" "${f[@]}" --root="$here" -o "$LEAN_PATH/AllBatches665.olean" "$here/AllBatches665.lean" | tee "$out/batches.txt"
timeout 65s "$lean" "${f[@]}" --root="$other" -o "$LEAN_PATH/KernelEffectCodec665.olean" "$other/KernelEffectCodec665.lean" | tee "$out/effects.txt"
timeout 65s "$lean" "${f[@]}" --root="$other" --run "$other/KernelEffectRuntime665.lean" | tee "$out/runtime.txt"
python3 - "$out" <<'PY'
import re,sys
from pathlib import Path
d=Path(sys.argv[1]); seen=set()
for log,n in [('batches',8),('effects',11)]:
    a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(d/(log+'.txt')).read_text(),re.M)
    assert len(a)==n
    for k,v in a:
        assert k not in seen and {p.strip() for p in v.split(',') if p.strip()} <= {'propext','Classical.choice','Quot.sound'}
        seen.add(k)
x=(d/'runtime.txt').read_text().splitlines()
assert len(x)==8 and all(l.startswith('PASS ') for l in x)
print('C665 composition PASS: 19 new strict declarations and eight runtime comparisons, no fresh Rust')
PY
