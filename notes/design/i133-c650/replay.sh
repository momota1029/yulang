#!/usr/bin/env bash
set -euo pipefail
# Usage: bash replay.sh REPO LEAN_BINARY C649_STRICT_OBJECTS FRESH_OUTPUT
# Build the C649 closure first with the supervisor's build.py. Nothing here
# edits the checkout or trusts a new declaration from an unchecked object.
[[ $# == 4 ]]
repo=$(realpath "$1")
lean=$(realpath "$2")
old=$(realpath "$3")
mkdir -p "$4"
out=$(realpath "$4")
objects="$out/objects"
mkdir -p "$out/logs" "$objects"
# Lean finds a package root by namespace, not independently for each
# local module. Reuse the prior objects through links in one root.
cp -as "$old/." "$objects/"
export LEAN_PATH="$objects"
version=$("$lean" --version)
[[ "$version" == *"4.35.0"* && "$version" == *"eb6cafb7290e8bd5f2937522d8d804f58f02bafc"* ]]
printf '%s\n' "$version"
cd "$repo"
python3 notes/design/i133-c650/check-audit-originals.py > "$out/logs/original-bytes.txt"
while read -r sha path; do
  test "$(git hash-object -- "$path")" = "$sha"
done < notes/design/i133-c650/freeze-files.txt
cd "$repo/lean"
flags=(-j 1 --trust=0 -DwarningAsError=true)
for stem in Static Goal Proof Unloaded FullInert; do
  name="GeneralDeclarativeI65I74SurfaceA2I133${stem}650"
  rm -f -- "$objects/Yulang/$name.olean" "$objects/Yulang/$name.olean.private" \
    "$objects/Yulang/$name.olean.server"
  "$lean" "${flags[@]}" -o "$objects/Yulang/$name.olean" "Yulang/$name.lean"
  printf 'PASS strict new module %s\n' "$name"
done
"$lean" "${flags[@]}" Audit/I133C650Proof.lean > "$out/logs/axioms.txt"
"$lean" "${flags[@]}" --run Audit/I133C650Literal.lean > "$out/logs/literal.txt"
"$lean" "${flags[@]}" --run Audit/I133C650Runtime.lean > "$out/logs/runtime.txt"
"$lean" "${flags[@]}" --run Audit/I133C650Compatibility.lean > "$out/logs/compatibility.txt"
"$lean" "${flags[@]}" --run Audit/I133C650Matrix.lean > "$out/logs/matrix.txt"
python3 - "$out/logs" <<'PY'
import re,sys
from pathlib import Path
p=Path(sys.argv[1])
for name in ["axioms", "literal"]:
    s=(p/(name+".txt")).read_text()
    axioms=re.findall(r"depends on axioms: \[([^\]]*)\]",s)
    assert axioms, name
    allowed={"propext","Classical.choice","Quot.sound"}
    assert all({a.strip() for a in x.split(",") if a.strip()}<=allowed for x in axioms), name
    print(f"PASS {name}: {len(axioms)} audited declarations, standard axioms only")
    if name == "literal":
        assert "PASS exact original UTF-8 audit bytes meet the typed application's scan premise" in s
        print("PASS exact original audit scan premise of typed literal application")
for name in ["runtime","compatibility"]:
    lines=(p/(name+".txt")).read_text().splitlines()
    assert lines and all(x.startswith("PASS ") for x in lines), name
    print(f"PASS {name}: {len(lines)} checks")
matrix=(p/"matrix.txt").read_text().strip()
assert matrix == "PASS 84 full source-bundle matrix cases"
print(matrix)
PY
