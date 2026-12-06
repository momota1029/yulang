#!/usr/bin/env bash
set -euo pipefail
# CHECKOUT LEAN_BINARY EMPTY_OUTPUT
[[ $# = 3 ]]
repo=$(realpath "$1")
lean=$(realpath "$2")
mkdir -p "$3"
out=$(realpath "$3")
test -z "$(find "$out" -mindepth 1 -maxdepth 1 -print -quit)"
here="$repo/notes/design/i134-c664"
old="$repo/notes/design/i134-c663"
while read -r hash path; do
  test "$(git hash-object -- "$repo/$path")" = "$hash"
done < "$here/label-inputs.sha"
python3 - "$repo" <<'PY'
from pathlib import Path
import re,sys
root=Path(sys.argv[1])
def body(path, name):
    text=(root/path).read_text()
    result=re.findall(r"^def "+name+r" \(name : String\) : Nat :=\n  ([^\n]+)$",text,re.M)
    assert len(result)==1
    return result[0]
assert body("lean/Yulang/GeneralDeclarativeI65I74SurfaceA1Goal570.lean","labelKey")==body("notes/design/i134-c664/LabelDecode664.lean","originalLabelFormula")
old=(root/"notes/design/i134-c663/replay.log").read_text()
assert "\n(28, (32, (111, 111)))\nPASS both authored graphs independently read;" in old
print("PASS exact original label equation and archived before/after graph evidence (not re-executed here)")
PY
flags=(-j 1 --trust=0 -DwarningAsError=true)
export LEAN_PATH="$out"
"$lean" --version | grep -F 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
timeout 45s "$lean" "${flags[@]}" --root="$here" -o "$out/LabelDecode664.olean" "$here/LabelDecode664.lean" | tee "$out/audit.txt"
timeout 45s "$lean" "${flags[@]}" --root="$here" --run "$here/LabelRuntime664.lean" "$old/fixtures/before.yu" "$old/fixtures/after.yu" | tee "$out/runtime.txt"
python3 - "$out" <<'PY'
from pathlib import Path
import re,sys
out=Path(sys.argv[1])
a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(out/'audit.txt').read_text(),re.M)
assert len(a)==10 and len({name for name,_ in a})==10
assert all({v.strip() for v in deps.split(',') if v.strip()} <= {'propext','Classical.choice','Quot.sound'} for _,deps in a)
r=(out/'runtime.txt').read_text().splitlines()
assert len(r)==9 and all(l.startswith('PASS ') for l in r)
print('C664 I-134 preparation PASS: ten strict declarations, nine runtime comparisons; no freeze')
PY
