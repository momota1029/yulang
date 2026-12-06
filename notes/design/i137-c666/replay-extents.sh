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
here="$repo/notes/design/i137-c666"
fixture="$repo/notes/design/i137-c661/fixtures/reserved-argument.yu"
test "$(git hash-object -- "$rust/lexical/item.rs")" = 73ffe2841dd56496523305fa16b2b89521a0364d
test "$(git hash-object -- "$fixture")" = df8221768f7224c64d0ce48e920c5d765a2cf628
echo 'PASS exact pinned Rust Item source and original C651 fixture blob'
mkdir "$out/objects"
export LEAN_PATH="$out/objects"
f=(-j 1 --trust=0 -DwarningAsError=true)
"$lean" --version | grep -F eb6cafb7290e8bd5f2937522d8d804f58f02bafc
for m in ItemExtent666 OriginalItem666; do
 timeout 45s "$lean" "${f[@]}" --root="$here" -o "$LEAN_PATH/$m.olean" "$here/$m.lean" | tee "$out/$m.txt"
done
timeout 45s "$lean" "${f[@]}" --root="$here" --run "$here/ItemRuntime666.lean" "$fixture" | tee "$out/runtime.txt"
python3 - "$out" <<'PY'
import re,sys
from pathlib import Path
p=Path(sys.argv[1]); seen=set()
for m,n in [('ItemExtent666',6),('OriginalItem666',3)]:
    a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(p/(m+'.txt')).read_text(),re.M)
    assert len(a)==n
    for k,d in a:
        assert k not in seen and {x.strip() for x in d.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'}
        seen.add(k)
q=(p/'runtime.txt').read_text().splitlines()
assert len(q)==7 and all(l.startswith('PASS ') for l in q)
print('C666 extent PASS: nine strict declarations and seven comparisons; no fresh Rust')
PY
