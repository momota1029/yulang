#!/usr/bin/env bash
set -euo pipefail
# CHECKOUT LEAN_BINARY VERIFIED_C662_I134_OBJECTS EMPTY_OUTPUT
[[ $# == 4 ]]
repo=$(realpath "$1")
lean=$(realpath "$2")
base=$(realpath "$3")
mkdir -p "$4"
out=$(realpath "$4")
test -z "$(find "$out" -mindepth 1 -maxdepth 1 -print -quit)"
here="$repo/notes/design/i134-c663"
prev="$repo/notes/design/i134-c662"
test -f "$base/Yulang/GeneralDeclarativeI65I74SurfaceA2I134RecordView660.olean"
export LEAN_PATH="$out:$base"
flags=(-j 1 --trust=0 -DwarningAsError=true)
"$lean" --version | grep -F 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
while read -r sha path; do
  test "$(git hash-object -- "$repo/$path")" = "$sha"
done < "$here/fixture-and-input.sha"
python3 - "$here" <<'PY'
from pathlib import Path
from sys import argv
d = Path(argv[1]) / "fixtures"
a,b = [(d / (n+".yu")).read_bytes() for n in ("before","after")]
marker=b"enum e = t\n\n"
assert a.count(marker)==1 and b==a.replace(marker,marker+b"enum sparec = extra\n\n")
print("PASS exact one-declaration insertion")
PY
timeout 45s "$lean" "${flags[@]}" --root="$prev" -o "$out/OriginView662.olean" "$prev/OriginView662.lean" | tee "$out/old-audit.log"
timeout 45s "$lean" "${flags[@]}" --root="$here" -o "$out/AuthoredPair663.olean" "$here/AuthoredPair663.lean"
timeout 45s "$lean" "${flags[@]}" --root="$here" "$here/AllocationLaw663.lean" | tee "$out/new-audit.log"
timeout 45s "$lean" "${flags[@]}" --root="$here" --run "$here/AuthoredPair663.lean" | tee "$out/runtime.log"
python3 - "$out" <<'PY'
from pathlib import Path
import re, sys
p=Path(sys.argv[1])
for log,n in (("old-audit",5),("new-audit",3)):
    a=re.findall(r"depends on axioms: \[([^\]]*)\]",(p / (log+".log")).read_text())
    assert len(a)==n and all({x.strip() for x in s.split(",")} <= {"propext","Classical.choice","Quot.sound"} for s in a)
assert (p/"runtime.log").read_text().startswith("(28, (32, (111, 111)))\nPASS")
print("I-134 C663 scoped preparation: three new strict declarations and one independently loaded authored pair")
PY
