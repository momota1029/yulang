#!/usr/bin/env bash
set -euo pipefail
# Usage: bash replay.sh REPO LEAN_BINARY VERIFIED_C650_OBJECTS AUDIT_INTEGRATION_DIR FRESH_OUTPUT
[[ $# == 5 ]]
repo=$(realpath "$1")
lean=$(realpath "$2")
old=$(realpath "$3")
audit=$(realpath "$4")
mkdir -p "$5"
out=$(realpath "$5")
[[ ! -e "$out/objects" ]]
objects="$out/objects"
mkdir -p "$out/logs" "$objects"
cp -as "$old/." "$objects/"
export LEAN_PATH="$objects"
version=$("$lean" --version)
[[ "$version" == *"4.35.0"* && "$version" == *"eb6cafb7290e8bd5f2937522d8d804f58f02bafc"* ]]
printf '%s\n' "$version"
cd "$repo"
here=notes/design/i136-c651
while read -r sha path; do
  test "$(git hash-object -- "$path")" = "$sha"
done < "$here/freeze.txt"
printf '%s\n' 'PASS frozen C651 blobs'
flags=(-j 1 --trust=0 -DwarningAsError=true)
for stage in Syntax Goal Proof Inert; do
  f="Yulang/GeneralDeclarativeI65I74SurfaceA2I136${stage}651"
  rm -f -- "$objects/$f.olean" "$objects/$f.olean.private" "$objects/$f.olean.server"
  "$lean" --root="$repo/lean" "${flags[@]}" -o "$objects/$f.olean" "$repo/lean/$f.lean" > "$out/logs/$stage.txt"
  printf 'PASS strict new module %s\n' "$f"
done
for stage in LiteralBlocks Proof LiteralLoad LiteralRoster LiteralWindows LiteralStatic Literal; do
  f="Audit/I136C651$stage"
  rm -f -- "$objects/$f.olean" "$objects/$f.olean.private" "$objects/$f.olean.server"
  "$lean" --root="$repo/lean" "${flags[@]}" -o "$objects/$f.olean" "$repo/lean/$f.lean" > "$out/logs/audit-$stage.txt"
  printf 'PASS strict audit module %s\n' "$f"
done
"$lean" --root="$repo" "${flags[@]}" --run "$repo/$here/Runtime.lean" \
  "$repo/$here/fixtures" "$audit/fixtures" > "$out/logs/runtime.txt"
"$lean" --root="$audit/probes" "${flags[@]}" --run "$audit/probes/Runtime.lean" \
  "$audit/fixtures" > "$out/logs/runtime-650-supervisor.txt"
(
  cd "$repo/lean"
  for probe in Runtime Compatibility Matrix; do
    "$lean" "${flags[@]}" --run "Audit/I133C650$probe.lean" > "$out/logs/legacy-$probe.txt"
  done
)
python3 - "$out/logs" <<'PY'
from pathlib import Path
import re, sys
root = Path(sys.argv[1])
allowed = {"propext", "Classical.choice", "Quot.sound"}
checks = re.findall(r"depends on axioms: \[([^\]]*)\]", (root/"audit-Proof.txt").read_text() + (root/"audit-Literal.txt").read_text())
assert len(checks) == 15
assert all({x.strip() for x in c.split(",") if x.strip()} <= allowed for c in checks)
print(f"PASS {len(checks)} C651 declarations with standard axioms only")
for name, count in (("runtime", 15), ("runtime-650-supervisor", 54),
                    ("legacy-Runtime", 87), ("legacy-Compatibility", 19)):
    lines = (root/f"{name}.txt").read_text().splitlines()
    assert len(lines) == count and all(s.startswith("PASS ") for s in lines)
    print(f"PASS {name}: {len(lines)} checks")
assert (root/"legacy-Matrix.txt").read_text().strip() == "PASS 84 full source-bundle matrix cases"
print("PASS legacy-Matrix: 84 original source bundles")
PY
