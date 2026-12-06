#!/usr/bin/env bash
set -euo pipefail
# Published work, Lean binary, checked C671 diagnostic packet replay,
# checked C671 archive join, checked C671 exact proof delta, empty output, pinned fixtures.
[[ $# = 7 ]]
repo=$(realpath "$1")
lean=$(realpath "$2")
packet=$(realpath "$3")
join=$(realpath "$4")
proof=$(realpath "$5")
mkdir -p "$6"; dest=$(realpath "$6")
fixtures=$(realpath "$7")
test -z "$(find "$dest" -mindepth 1 -maxdepth 1 -print -quit)"
here="$repo/notes/design/i137-c671"
prev="$repo/notes/design/i137-c670"
raw="$prev/RawBridgeGap670.lean"
test "$(git hash-object -- "$raw")" = 614bcf0cc619c26c30825c9397083d34cb1436d3
test "$(head -1 "$raw")" = 'import CoordinateFit670'
test -s "$join/objects/JoinedArchived671.olean"
test -s "$proof/objects/ArchivedDomain671.olean"
mkdir "$dest/objects" "$dest/combined" "$dest/shim"
python3 - "$dest/combined" "$join/combined" "$proof/objects" <<'PY'
import sys
from pathlib import Path
dest=Path(sys.argv[1])
for root in map(Path,sys.argv[2:]):
 for f in sorted((root/'Yulang').rglob('*.olean')):
  t=dest/f.relative_to(root);t.parent.mkdir(parents=True,exist_ok=True)
  if t.is_symlink():assert t.resolve()==f.resolve(),(t,f)
  else:t.symlink_to(f.resolve())
PY
out="$packet/c670"
source <(sed -n '/^a="\$out\/gap\//,/^export LEAN_PATH=/{ /^mkdir /d; p; }' "$prev/replay-binding-whitespace.sh")
unprojected=$(tr ':' '\n' <<< "$LEAN_PATH" | grep -vF "$out/gap/fit/env/nodes/localscope/frozen/objects" | paste -sd:)
export LEAN_PATH="$dest/objects:$dest/combined:$proof/objects:$join/objects:$unprojected"
{ printf 'import FrozenBridge670\n'; tail -n +2 "$raw"; } > "$dest/shim/RawBridgeGap670.lean"
tail -n +2 "$raw" | cmp - <(tail -n +2 "$dest/shim/RawBridgeGap670.lean")
while read -r sha f; do test "$(git hash-object -- "$fixtures/$f")" = "$sha"; done < "$here/c650-fixtures.sha"
flags=(-j 1 --trust=0 -DwarningAsError=true)
timeout 185s "$lean" "${flags[@]}" --root="$dest/shim" -o "$dest/objects/RawBridgeGap670.olean" "$dest/shim/RawBridgeGap670.lean" | tee "$dest/prerequisites.txt"
for m in DiagnosticPacket671 DiagnosticCompleteness671;do
 timeout 185s "$lean" "${flags[@]}" --root="$here" -o "$dest/objects/$m.olean" "$here/$m.lean" | tee -a "$dest/prerequisites.txt"
done
timeout 185s "$lean" "${flags[@]}" --root="$here" -o "$dest/objects/JoinedSourceDomain671.olean" "$here/JoinedSourceDomain671.lean" | tee "$dest/axioms.txt"
timeout 185s "$lean" "${flags[@]}" --root="$here" --run "$here/JoinedSourceDomainRuntime671.lean" "$fixtures" "$repo/notes/design/i137-c661/fixtures" | tee "$dest/runtime.txt"
python3 - "$dest" <<'PY'
import sys,re
from pathlib import Path
d=Path(sys.argv[1])
for name,c in [('prerequisites.txt',14),('axioms.txt',4)]:
 results=re.findall(r"^'(.*?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(d/name).read_text(),re.M)
 assert len(results)==len({n for n,a in results})==c, (name,results)
 assert all({x.strip() for x in s.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'} for n,s in results)
r=(d/'runtime.txt').read_text().splitlines()
assert len(r)==4 and all(x.startswith('PASS ') for x in r)
print('C671 joined original domain with diagnostic-only native obligation PASS: 4 new declarations and 4 controls; native completeness remains a premise')
PY
