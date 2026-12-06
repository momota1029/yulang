#!/usr/bin/env bash
set -euo pipefail
# Usage: bash replay-ownership.sh REPO LEAN_BINARY VERIFIED_C661_LITERAL_OBJECTS FRESH_OUTPUT
[[ $# == 4 ]]
repo=$(realpath "$1")
lean=$(realpath "$2")
base=$(realpath "$3")
mkdir -p "$4"
out=$(realpath "$4")
[[ ! -e "$out/objects" ]]
mkdir -p "$out/objects" "$out/logs"
cp -as "$base/." "$out/objects/"
rm -f "$out/objects"/Literal661.olean*
export LEAN_PATH="$out/objects"
cd "$repo"
here="notes/design/i137-c661"
version=$("$lean" --version)
[[ "$version" == *"4.35.0"* && "$version" == *"eb6cafb7290e8bd5f2937522d8d804f58f02bafc"* ]]
echo "$version"
flags=(-j 1 --trust=0 -DwarningAsError=true --root="$repo/$here")
for name in Literal661 Ownership661 ByteSpans661 ExampleWindows661 TerminalSeam661; do
  timeout -k 5s 55s "$lean" "${flags[@]}" -o "$out/objects/$name.olean" "$repo/$here/$name.lean" > "$out/logs/$name.txt" 2>&1
  echo "PASS focused strict $name"
done
python3 - "$out/logs" <<'PY'
from pathlib import Path
import re,sys
r=Path(sys.argv[1]); files=["Ownership661","ByteSpans661","ExampleWindows661","TerminalSeam661"]
x="".join((r/(m+".txt")).read_text() for m in files)
pat=r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
z=re.findall(pat,x,re.M)
assert len(z)==9 and len({n for n,_ in z})==9
assert all({a.strip() for a in axioms.split(",") if a.strip()} <= {"propext","Classical.choice","Quot.sound"} for _,axioms in z)
print("PASS 9 original-window ownership declarations with standard axioms only")
PY
cat "$out/logs/"{Ownership661,ByteSpans661,ExampleWindows661,TerminalSeam661}.txt
