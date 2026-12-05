#!/usr/bin/env bash
set -euo pipefail
# REPO contains the published C654 tree readback. AUDIT_ROOT is exactly
# notes/design on the pinned integration/m1-final tree. Use prior strict
# C653 objects and an empty output location (never builds the whole project).
if [[ $# != 5 ]]; then
  printf 'Usage: bash %s REPO LEAN_BINARY VERIFIED_C653_OBJECTS AUDIT_ROOT FRESH_OUTPUT\n' "$0"
  exit 2
fi
repo=$(realpath "$1")
lean=$(realpath "$2")
old=$(realpath "$3")
audits=$(realpath "$4")
mkdir -p "$5"
out=$(realpath "$5")
[[ ! -e "$out/objects" ]]
mkdir -p "$out/objects" "$out/logs"
cp -as "$old/." "$out/objects/"
export LEAN_PATH="$out/objects"
version=$("$lean" --version)
[[ "$version" == *"4.35.0"* && "$version" == *"eb6cafb7290e8bd5f2937522d8d804f58f02bafc"* ]]
printf '%s\n' "$version"
cd "$repo"
flags=(-j 1 --trust=0 -DwarningAsError=true)
here=notes/design/i134-c654
for module in StaticRows Static WhereRoster WhereInput Decision WhereLeaf Literal Dictionary FaultOrder Anchors NominalType Nominal NominalDict Boundary ReleaseOrigins PhysicalFlow Observer PhysicalValue GroundDefer Noninterference; do
  f=Yulang/GeneralDeclarativeI65I74SurfaceA2I134${module}654
  rm -f -- "$out/objects/$f.olean"{,.private,.server}
  timeout 150s "$lean" --root="$repo/lean" "${flags[@]}" -o "$out/objects/$f.olean" "$repo/lean/$f.lean" > "$out/logs/$module.txt"
  printf 'PASS strict module %s\n' "$f"
done
for part in I134C654 I134C654Supplement I134C654Wiring; do
  f=Audit/$part
  rm -f -- "$out/objects/$f.olean"{,.private,.server}
  timeout 190s "$lean" --root="$repo/lean" "${flags[@]}" -o "$out/objects/$f.olean" "$repo/lean/$f.lean" >> "$out/logs/axioms.txt"
done
old="$repo/notes/design/i134-c652/fixtures"
for test in StaticRuntime WhereRuntime DictionaryRuntime NominalRuntime ReleaseRuntime ObserverRuntime ValueRuntime ClosedRuntime; do
  timeout 120s "$lean" "${flags[@]}" --root="$repo" --run "$repo/$here/$test.lean" "$old" "$repo/$here/fixtures" > "$out/logs/$test.txt"
done
timeout 190s "$lean" "${flags[@]}" --root="$repo" "$repo/$here/SmallStatic.lean" > "$out/logs/small.txt"
timeout 190s "$lean" "${flags[@]}" --root="$repo" "$repo/$here/SmallRow.lean" > "$out/logs/small-row.txt"
timeout 120s "$lean" "${flags[@]}" --root="$repo" --run "$repo/notes/design/i134-c653/Runtime.lean" "$old" > "$out/logs/c653.txt"
timeout 120s "$lean" "${flags[@]}" --root="$repo" --run "$repo/notes/design/i134-c652/Runtime.lean" "$old" > "$out/logs/c652.txt"
prior="$audits/supervisor-audit-2026-12-05-c650"
timeout 100s "$lean" "${flags[@]}" --root="$repo" --run "$repo/notes/design/i136-c651/Runtime.lean" \
  "$repo/notes/design/i136-c651/fixtures" "$prior/fixtures" > "$out/logs/c651.txt"
timeout 100s "$lean" "${flags[@]}" --root="$prior/probes" --run "$prior/probes/Runtime.lean" \
  "$prior/fixtures" > "$out/logs/c650-supervisor.txt"
prior="$audits/supervisor-audit-2026-12-05-c649"
timeout 100s "$lean" "${flags[@]}" --root="$prior/probes" --run "$prior/probes/Runtime.lean" \
  "$prior/fixtures" > "$out/logs/c649-supervisor.txt"
(
  cd "$repo/lean"
  timeout 75s "$lean" "${flags[@]}" --run Audit/I127C640Runtime.lean > "$out/logs/c640.txt"
  for which in Runtime Compatibility Matrix; do
    timeout 75s "$lean" "${flags[@]}" --run "Audit/I133C650$which.lean" > "$out/logs/c650-$which.txt"
  done
)
python3 - "$out/logs" <<'PY'
from pathlib import Path
import re,sys
root = Path(sys.argv[1])
allowed = {'propext','Classical.choice','Quot.sound'}
a = (root/'axioms.txt').read_text() + (root/'small.txt').read_text() + (root/'small-row.txt').read_text()
assert 'error:' not in a and 'warning:' not in a and 'sorryAx' not in a
matches = re.findall(r"depends on axioms: \[([^\]]*)\]", a)
free = a.count('does not depend on any axioms')
assert len(matches) + free == 102
assert all({e.strip() for e in s.split(',') if e.strip()} <= allowed for s in matches)
print(f'PASS {len(matches)+free} axiom checks (standard only)')
for name,count in [('StaticRuntime',10),('WhereRuntime',9),('DictionaryRuntime',9),('NominalRuntime',5),('ReleaseRuntime',7),('ObserverRuntime',11),('ValueRuntime',7),('ClosedRuntime',4),('c653',33),('c652',36),('c651',15),('c650-supervisor',54),
                   ('c649-supervisor',61),('c640',12),('c650-Runtime',87),('c650-Compatibility',19)]:
    lines=(root/(name+'.txt')).read_text().splitlines()
    actual=sum(l.startswith('PASS ') for l in lines)
    assert actual == count,(name,actual,count)
    print(f'PASS {name}: {actual} controls')
assert (root/'c650-Matrix.txt').read_text().strip() == 'PASS 84 full source-bundle matrix cases'
print('PASS c650-Matrix: 84 bundles')
PY
