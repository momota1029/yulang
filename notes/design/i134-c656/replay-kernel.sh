#!/usr/bin/env bash
set -eu
if [[ $# != 4 ]]; then echo "Usage: $0 SOURCE_ROOT LEAN OCCURRENCE_STAGE_OBJECTS OUTPUT"; exit 2; fi
src=$(realpath "$1")
lean=$(realpath "$2")
base=$(realpath "$3")
mkdir -p "$4"
out=$(realpath "$4")
[[ ! -e "$out/objects" ]]
mkdir -p "$out/objects" "$out/logs"
cp -as "$base/." "$out/objects/"
cd "$src"
export LEAN_PATH="$out/objects"
flags=(-j 1 --trust=0 -DwarningAsError=true)
v=$("$lean" --version)
[[ "$v" == *"4.35.0"* && "$v" == *eb6cafb7290e8bd5f2937522d8d804f58f02bafc* ]]
printf '%s\n' "$v"
m=Yulang/GeneralDeclarativeI65I74SurfaceA2I134OffsetTape656
d=notes/design/i134-c656
rm -f "$out/objects/$m.olean" "$out/objects/$m.olean.server" "$out/objects/$m.olean.private" "$out/objects/$m.ir"
timeout 80s "$lean" --root="$src/lean" "${flags[@]}" -o "$out/objects/$m.olean" "$src/lean/$m.lean" > "$out/logs/module.txt"
timeout 80s "$lean" --root="$src/lean" "${flags[@]}" "$src/lean/Audit/I134C656Offset.lean" > "$out/logs/offset-audit.txt"
for f in RawBlocks LoaderAgreement EntryProof ComponentDefs TerminalProof RosterProof RowProof ProducerProof UpperComponents; do
  rm -f "$out/objects/$f.olean" "$out/objects/$f.olean.server" "$out/objects/$f.olean.private" "$out/objects/$f.ir"
  timeout 190s "$lean" --root="$src/$d" "${flags[@]}" -o "$out/objects/$f.olean" "$src/$d/$f.lean" > "$out/logs/$f.txt"
  echo "PASS strict $f"
done
timeout 105s "$lean" --root="$src/$d" "${flags[@]}" "$src/$d/RetainedKernel.lean" > "$out/logs/retained-kernel.txt"
python3 - "$out/logs" <<'PY'
from pathlib import Path
import re,sys
p=Path(sys.argv[1])
files=('offset-audit.txt','RawBlocks.txt','LoaderAgreement.txt','EntryProof.txt','UpperComponents.txt','retained-kernel.txt')
text=''.join((p/n).read_text() for n in files)
a=re.findall(r'depends on axioms: \[([^]]*)\]',text)
assert len(a)+text.count('does not depend on any axioms')==11
assert all({t.strip() for t in row.split(',')} <= {'propext','Classical.choice','Quot.sound'} for row in a)
print('PASS original 527-byte final application and wrong ordinal: eleven standard-only audits')
PY
