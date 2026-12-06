#!/usr/bin/env bash
set -euo pipefail
# Checked published repo, Lean binary, verified original C651 build result,
# checked C671 matrix replay output, empty output, C650 fixtures.
[[ $# = 6 ]]
repo=$(realpath "$1")
lean=$(realpath "$2")
archive=$(realpath "$3")
packet=$(realpath "$4")
mkdir -p "$5"
dest=$(realpath "$5")
test -z "$(find "$dest" -mindepth 1 -maxdepth 1 -print -quit)"
fixtures=$(realpath "$6")
here="$repo/notes/design/i137-c671"
prev="$repo/notes/design/i137-c670"
origModule=Yulang.GeneralDeclarativeI65I74SurfaceA2I136Goal651
test -s "$archive/objects/Yulang/GeneralDeclarativeI65I74SurfaceA2I136Goal651.olean"
while read -r sha name; do test "$(git hash-object -- "$fixtures/$name")" = "$sha"; done < <(cat "$here/c650-fixtures.sha" "$here/full-additional-fixtures.sha")
out="$packet/c670"
source <(sed -n '/^a="\$out\/gap\//,/^export LEAN_PATH=/{ /^mkdir /d; p; }' "$prev/replay-binding-whitespace.sh")
mkdir "$dest/objects" "$dest/shim" "$dest/combined" "$dest/combined/Yulang"
python3 - "$dest/combined" "$archive/objects" "$out" <<'PYLINK'
import sys
from pathlib import Path
dest,archive,packet=map(Path,sys.argv[1:])
for f in sorted(archive.rglob('*.olean')):
 t=dest/f.relative_to(archive);t.parent.mkdir(parents=True,exist_ok=True)
 t.symlink_to(f.resolve())
support={}
for f in sorted(packet.rglob('I137*.olean')):
 if f.parent.name!='Yulang':continue
 if f.name in support:
  assert f.read_bytes()==support[f.name].read_bytes(),f
 else:support[f.name]=f
assert set(support)=={'I137C661Prefix.olean','I137C662Observer.olean','I137C663NormalString.olean','I137C663Prefix.olean'},support
for n,f in sorted(support.items()): (dest/'Yulang'/n).symlink_to(f.resolve())
PYLINK
# Preserve C670's actual bridge source verbatim, but bind its archive import
# to the exact original module rather than a static-only slice with stubbed normal.
unprojected=$(tr ':' '\n' <<< "$LEAN_PATH" | grep -vF "$out/gap/fit/env/nodes/localscope/frozen/objects" | paste -sd:)
export LEAN_PATH="$dest/objects:$dest/combined:$unprojected"
printf 'import %s\n' "$origModule" > "$dest/shim/FrozenStatic670.lean"
flags=(-j 1 --trust=0 -DwarningAsError=true)
timeout 185s "$lean" "${flags[@]}" --root="$dest/shim" -o "$dest/objects/FrozenStatic670.olean" "$dest/shim/FrozenStatic670.lean"
timeout 185s "$lean" "${flags[@]}" --root="$prev" -o "$dest/objects/FrozenBridge670.olean" "$prev/FrozenBridge670.lean" | tee "$dest/bridge-audit.txt"
for mod in UnchangedNormal671 JoinedArchived671; do
 timeout 185s "$lean" "${flags[@]}" --root="$here" -o "$dest/objects/$mod.olean" "$here/$mod.lean"
done | tee "$dest/axioms.txt"
for name in UnchangedNormalRuntime671 JoinedArchivedRuntime671; do
 timeout 185s "$lean" "${flags[@]}" --root="$here" --run "$here/$name.lean" "$fixtures" "$repo/notes/design/i137-c661/fixtures"
done | tee "$dest/runtime.txt"
python3 - "$dest" <<'PY'
import sys,re
from pathlib import Path
d=Path(sys.argv[1])
for name,c in [('bridge-audit.txt',8),('axioms.txt',7)]:
 results=re.findall(r"^'(.*?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(d/name).read_text(),re.M)
 assert len(results)==len({n for n,a in results})==c, (name,results)
 assert all({x.strip() for x in s.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'} for n,s in results)
rows=(d/'runtime.txt').read_text().splitlines()
assert len(rows)==26 and all(r.startswith('PASS ') for r in rows), rows
print('C671 exact archived normal plus controlled diagnostic composition PASS: 7 strict declarations and 26 controls; no native parser claim')
PY
