#!/usr/bin/env bash
# Replay this focused cycle with strictly checked C656 objects; no Lake build.
set -euo pipefail
if [[ $# != 4 ]]; then echo "usage: $0 SOURCE_ROOT LEAN VERIFIED_C656_OBJECTS OUTPUT"; exit 2; fi
src="$(realpath "$1")"
lean="$(realpath "$2")"
base="$(realpath "$3")"
mkdir -p "$4"
out="$(realpath "$4")"
test ! -e "$out/objects"
mkdir -p "$out/objects" "$out/logs"
d="$src/notes/design/i134-c657"
v="$("$lean" --version)"
[[ "$v" == *"4.35.0"* && "$v" == *eb6cafb7290e8bd5f2937522d8d804f58f02bafc* ]]
printf '%s\n' "$v"
python3 - "$base" "$out/objects" <<'PY'
from pathlib import Path
import sys
base, out = map(Path, sys.argv[1:])
assert (base / "OrdinaryPrelude.olean").is_file()
assert (base / "OrdinaryReady.olean").is_file()
for p in base.rglob("*"):
    q = out / p.relative_to(base)
    if p.is_dir():
        q.mkdir(parents=True, exist_ok=True)
    elif p.is_file():
        q.parent.mkdir(parents=True, exist_ok=True)
        q.symlink_to(p.resolve())
PY
export LEAN_PATH="$out/objects"
flags=(-j 1 --trust=0 -DwarningAsError=true)
for m in OrdinaryNegative UpperGap; do
  name="Yulang/GeneralDeclarativeI65I74SurfaceA2I134${m}657"
  [[ -f "$src/lean/$name.lean" ]] || continue
  rm -f "$out/objects/$name.olean" "$out/objects/$name.olean.private" "$out/objects/$name.olean.server" "$out/objects/$name.ir"
  timeout 205s "$lean" --root="$src/lean" "${flags[@]}" -o "$out/objects/$name.olean" "$src/lean/$name.lean" >"$out/logs/$m.txt"
  echo "PASS strict $name"
done
for n in NegativeFiles NegativeHeadLex NegativeHeads NegativeMethodLex NegativeStatic NegativeCandidateLex NegativeInputs NegativePrelude NegativeFinal \
  PureData PureBytes PureSpelling PureClean PureBlockData PureTape0 PureTape1 PureTape2 PureFrames PureLoader PureReadTable PureArgument \
  PureStaticRoster PureStaticNames PureStatic PurePrelude PureSelected PureReady ReceiptInputs657 ReceiptSingleton657 ReceiptTranspose657 ReceiptHidden657 StrictRowsActual657 ReceiptMutations657 \
  OpaqueReceiver657 OpaqueElection657 UpperGapActual NominalGap657 FallbackObserved FallbackRoster657 \
  FallbackExact657 FallbackReplay657 FallbackApplication657 OpaqueBoundary657 FallbackMember657 \
  FallbackExtension657 FallbackErasure657 FallbackMemberInput657 FallbackMemberActual657 FallbackExtensionActual657 FallbackCompat657; do
  [[ -f "$d/$n.lean" ]] || continue
  rm -f "$out/objects/$n.olean" "$out/objects/$n.olean.private" "$out/objects/$n.olean.server" "$out/objects/$n.ir"
  timeout 205s "$lean" --root="$d" "${flags[@]}" -o "$out/objects/$n.olean" "$d/$n.lean" >"$out/logs/$n.txt"
  echo "PASS strict $n"
done
for n in I134OrdinaryNegative657 I134UpperGap657; do
  [[ -f "$src/lean/Audit/$n.lean" ]] || continue
  rm -f "$out/objects/$name.olean" "$out/objects/$name.olean.private" "$out/objects/$name.olean.server" "$out/objects/$name.ir"
  timeout 205s "$lean" --root="$src/lean" "${flags[@]}" "$src/lean/Audit/$n.lean" >"$out/logs/$n.txt"
done
timeout 120s "$lean" --root="$d" "${flags[@]}" --run "$d/Runtime657.lean" | tee "$out/logs/runtime.txt"
if [[ -f "$d/FallbackRuntime657.lean" ]]; then
  timeout 120s "$lean" --root="$d" "${flags[@]}" --run "$d/FallbackRuntime657.lean" | tee "$out/logs/runtime-fallback.txt"
fi
python3 - "$out/logs" <<'PY'
from pathlib import Path
import re, sys
paths=Path(sys.argv[1])
logs='\n'.join(p.read_text() for p in sorted(paths.glob("*.txt")))
assert "sorryAx" not in logs
groups=re.findall(r'depends on axioms: \[([^]]*)\]',logs)
for g in groups:
    assert {x.strip() for x in g.split(",")} <= {"propext","Classical.choice","Quot.sound"}
assert sum(line.startswith("PASS ") for line in (paths/"runtime.txt").read_text().splitlines()) == 6
assert not (paths/"runtime-fallback.txt").exists() or sum(
    line.startswith("PASS ") for line in (paths/"runtime-fallback.txt").read_text().splitlines()) == 6
print(f"PASS standard axioms: {len(groups) + logs.count('does not depend on any axioms')} queries")
PY
