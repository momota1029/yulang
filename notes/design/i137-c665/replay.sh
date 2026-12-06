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
obs="$repo/lean/Yulang/I137C662Observer.lean"
dec="$repo/notes/design/i134-c664/LabelDecode664.lean"
before="$repo/notes/design/i134-c663/fixtures/before.yu"
after="$repo/notes/design/i134-c663/fixtures/after.yu"
test "$(git hash-object -- "$rust/structural_diagnostic.rs")" = a125d90461f9b9e2f5b8227787bc75d234fc7649
test "$(git hash-object -- "$obs")" = ee8b87269ce6301b47b267918ced469b84df31a6
test "$(git hash-object -- "$dec")" = 610505a8a233ebe046138070705f89c525983939
test "$(git hash-object -- "$before")" = c9fbea264da555012fd10df70052cc238f63e1ff
test "$(git hash-object -- "$after")" = 60cab60731af15083dec52c653dcb9896c6a32ba
echo 'PASS original Rust structural walk, exact C662 observer, C664 decoder and both C663 source fixtures'
test "$(head -1 "$obs")" = 'import Yulang.I137C662Seal'
mkdir -p "$out/source/Yulang" "$out/objects/Yulang"
{ printf 'import Std\n'; tail -n +2 "$obs"; } > "$out/source/Yulang/I137C662Observer.lean"
export LEAN_PATH="$out/objects"
flags=(-j 1 --trust=0 -DwarningAsError=true)
"$lean" --version | grep -F 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
timeout 60s "$lean" "${flags[@]}" --root="$out/source" -o "$out/objects/Yulang/I137C662Observer.olean" "$out/source/Yulang/I137C662Observer.lean"
timeout 60s "$lean" "${flags[@]}" --root="$(dirname "$dec")" -o "$out/objects/LabelDecode664.olean" "$dec" > "$out/old-label-audit.txt"
for name in ErrorRun665 ObserverGroup665; do
  timeout 60s "$lean" "${flags[@]}" --root="$here" -o "$out/objects/$name.olean" "$here/$name.lean" | tee "$out/$name.txt"
done
timeout 60s "$lean" "${flags[@]}" --root="$other" -o "$out/objects/CanonicalRows665.olean" "$other/CanonicalRows665.lean" | tee "$out/CanonicalRows665.txt"
timeout 60s "$lean" "${flags[@]}" --root="$here" --run "$here/GroupRuntime665.lean" | tee "$out/group-runtime.txt"
timeout 60s "$lean" "${flags[@]}" --root="$other" --run "$other/RowRuntime665.lean" "$before" "$after" | tee "$out/row-runtime.txt"
python3 - "$out" <<'PY'
from pathlib import Path
import re,sys
r=Path(sys.argv[1])
seen=set()
for f,n in [('ErrorRun665',6),('ObserverGroup665',4),('CanonicalRows665',11)]:
  a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(r/(f+'.txt')).read_text(),re.M)
  assert len(a)==n
  for q,v in a:
    assert q not in seen and {x.strip() for x in v.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'}
    seen.add(q)
for f,n in [('group-runtime',6),('row-runtime',8)]:
  a=(r/(f+'.txt')).read_text().splitlines()
  assert len(a)==n and all(x.startswith('PASS ') for x in a)
print('C665 scoped PASS: 21 new strict declarations and 14 runtime comparisons, no fresh Rust')
PY
