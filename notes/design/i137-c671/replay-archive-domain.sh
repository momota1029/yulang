#!/usr/bin/env bash
set -euo pipefail
# Published work, Lean compiler, C651 Goal archive object root, C651 Proof original source capture, checked joined replay, empty output.
[[ $# = 6 ]]
repo=$(realpath "$1")
lean=$(realpath "$2")
goal=$(realpath "$3")
proof=$(realpath "$4")
joined=$(realpath "$5")
mkdir -p "$6"; dest=$(realpath "$6")
here="$repo/notes/design/i137-c671"
test "$goal" != "$dest"
test -s "$goal/objects/Yulang/GeneralDeclarativeI65I74SurfaceA2I136Goal651.olean"
test -s "$joined/objects/UnchangedNormal671.olean"
test -z "$(find "$dest" -mindepth 1 -maxdepth 1 -print -quit)"
test "$(sha256sum "$proof/closure.sha" | cut -d' ' -f1)" = 7498e847d6d1702413b323af0c8e6e2cc2a2e98486ad9c3e18f6cdff21fe01c2
mkdir "$dest/objects" "$dest/logs"
python3 - "$goal/objects" "$dest/objects" <<'PYLINK'
from pathlib import Path
import sys
root,dest=map(Path,sys.argv[1:])
for f in sorted(root.rglob('*.olean')):
 t=dest/f.relative_to(root);t.parent.mkdir(parents=True,exist_ok=True);t.symlink_to(f.resolve())
PYLINK
export LEAN_PATH="$dest/objects:$joined/objects"
flags=(-j 1 --trust=0 -DwarningAsError=true)
n=0
while read -r sha f; do
 stem=${f#lean/}; stem=${stem%.lean}
 if [[ ! -f "$goal/objects/$stem.olean" ]]; then
   test "$(git hash-object "$proof/$f")" = "$sha"
   mkdir -p "$dest/objects/$(dirname "$stem")"
   timeout 250s "$lean" "${flags[@]}" --root="$proof/lean" -o "$dest/objects/$stem.olean" "$proof/$f" > "$dest/logs/${stem//\//-}.log"
   n=$((n+1))
 fi
done < "$proof/closure.sha"
test "$n" = 16
echo 'PASS exact 16-module archive proof delta'
timeout 180s "$lean" "${flags[@]}" --root="$here" -o "$dest/objects/ArchivedDomain671.olean" "$here/ArchivedDomain671.lean" | tee "$dest/axioms.txt"
timeout 180s "$lean" "${flags[@]}" --root="$here" "$here/ArchivedInputAudit671.lean" | tee "$dest/original-axioms.txt"
python3 - "$dest" <<'PY'
import sys,re
from pathlib import Path
d=Path(sys.argv[1])
for name in ('axioms.txt','original-axioms.txt'):
 results=re.findall(r"^'(.*?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(d/name).read_text(),re.M)
 assert len(results)==len({n for n,a in results})==2, (name,results)
 assert all({x.strip() for x in s.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'} for n,s in results)
print('C671 archive original source-domain transfer PASS: 2 new and 2 existing audited declarations; gate conformance conditional')
PY
