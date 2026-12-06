#!/usr/bin/env bash
set -euo pipefail
# REPO PINNED_YU_SYNTAX_SRC LEAN_BINARY VERIFIED_C663_CORE_OUTPUT EMPTY_OUTPUT
[[ $# == 5 ]]
repo=$(realpath "$1")
rust=$(realpath "$2")
lean=$(realpath "$3")
base=$(realpath "$4")
mkdir -p "$5"
out=$(realpath "$5")
test -z "$(find "$out" -mindepth 1 -maxdepth 1 -print -quit)"
d="$repo/notes/design/i137-c664"
prior="$repo/notes/design/i137-c663"
fixtures="$repo/notes/design/i137-c661/fixtures"
export LEAN_PATH="$out:$base/objects"
flags=(-j 1 --trust=0 -DwarningAsError=true)
"$lean" --version | grep -F 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
while read -r sha path; do test "$(git hash-object -- "$repo/$path")" = "$sha"; done < "$d/prior-files.sha"
while read -r sha path; do test "$(git hash-object -- "$rust/$path")" = "$sha"; done < "$d/rust-slices.sha"
printf '%s\n' 'PASS nine inherited blobs, four pinned Rust source slices, no Rust execution'
timeout 40s "$lean" "${flags[@]}" --root="$prior" -o "$out/WordDispatch663.olean" "$prior/WordDispatch663.lean" >"$out/word-prior.log"
for m in Seam664 OriginalSeam664 Relocate664 OrdinaryLine664 WordSeam664; do
 timeout 45s "$lean" "${flags[@]}" --root="$d" -o "$out/$m.olean" "$d/$m.lean" | tee "$out/$m.log"
done
for m in SeamRuntime664 RelocateRuntime664; do
 timeout 60s "$lean" "${flags[@]}" --root="$d" --run "$d/$m.lean" "$fixtures" | tee "$out/$m.log"
done
python3 - "$out" <<'PY'
from pathlib import Path
import re,sys
p=Path(sys.argv[1])
counts=[('Seam664',6),('OriginalSeam664',2),('Relocate664',2),('OrdinaryLine664',5),('WordSeam664',3)]
seen=set()
for m,n in counts:
    a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",(p/(m+'.log')).read_text(),re.M)
    assert len(a)==n,(m,a)
    for k,v in a:
        assert k not in seen and {x.strip() for x in v.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'}
        seen.add(k)
for m,n in [('SeamRuntime664',27),('RelocateRuntime664',3)]:
    lines=(p/(m+'.log')).read_text().splitlines()
    assert len(lines)==n and all(x.startswith('PASS ') for x in lines),(m,lines)
print("C664 seam PASS: 18 unique strict audits, 30 runnable comparisons")
PY
