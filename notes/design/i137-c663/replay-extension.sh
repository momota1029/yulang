#!/usr/bin/env bash
set -euo pipefail
# CHECKOUT LEAN_BINARY VERIFIED_C663_REPLAY_OUTPUT VERIFIED_C662_ADDONS EMPTY_OUTPUT
[[ $# == 5 ]]
repo=$(realpath "$1")
lean=$(realpath "$2")
base=$(realpath "$3")
addons=$(realpath "$4")
mkdir -p "$5"
out=$(realpath "$5")
test -z "$(find "$out" -mindepth 1 -maxdepth 1 -print -quit)"
here="$repo/notes/design/i137-c663"
old="$repo/notes/design/i137-c661/fixtures"
cp -as "$base/objects/." "$out/"
test -f "$out/PrefixWindows663.olean"
test -f "$addons/objects/BoundObserver662.olean"
export LEAN_PATH="$out:$addons/objects"
flags=(-j 1 --trust=0 -DwarningAsError=true --root="$here")
"$lean" --version | grep -F 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
while read -r sha name; do
  test "$(git hash-object -- "$repo/$name")" = "$sha"
done < "$here/diagnostic-fixtures.sha"
timeout 70s "$lean" "${flags[@]}" -o "$out/GuardedDiagnostic663.olean" \
  "$here/GuardedDiagnostic663.lean" | tee "$out/diagnostic.log"
timeout 40s "$lean" "${flags[@]}" "$here/RootOrdinal663.lean" | tee "$out/ordinal.log"
timeout 80s "$lean" "${flags[@]}" --run "$here/DiagnosticRuntime663.lean" "$old" "$here/fixtures" | tee "$out/runtime.log"
timeout 45s "$lean" "${flags[@]}" "$here/WordDispatch663.lean" | tee "$out/word.log"
timeout 45s "$lean" "${flags[@]}" "$here/Emission663.lean" | tee "$out/emission.log"
timeout 45s "$lean" "${flags[@]}" "$here/PrefixExplain663.lean" | tee "$out/explain.log"
timeout 60s "$lean" "${flags[@]}" -o "$out/BoundGuard663.olean" "$here/BoundGuard663.lean" | tee "$out/bound.log"
timeout 80s "$lean" "${flags[@]}" --run "$here/BoundRuntime663.lean" "$old" | tee "$out/bound-runtime.log"
python3 - "$out" <<'PY'
from pathlib import Path
import re, sys
p = Path(sys.argv[1])
seen = set()
for name,n in (("diagnostic",5),("ordinal",6),("bound",4),("word",6),("emission",7),("explain",5)):
    log = (p / (name+".log")).read_text()
    found = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log,re.M)
    assert len(found)==n,found
    for decl,aa in found:
        assert decl not in seen,decl
        assert {a.strip() for a in aa.split(",") if a.strip()} <= {"propext","Classical.choice","Quot.sound"}
        seen.add(decl)
checks=(p/"runtime.log").read_text().splitlines()
assert len(checks)==10 and all(c.startswith("PASS ") for c in checks),checks
extra=(p/"bound-runtime.log").read_text().splitlines()
assert len(extra)==4 and all(c.startswith("PASS ") for c in extra),extra
print("C663 extension PASS: 33 unique standard-axiom checks, ten diagnostic and four synthetic observation comparisons")
PY
