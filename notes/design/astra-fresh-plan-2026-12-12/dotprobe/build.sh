#!/usr/bin/env bash
# /tmp/audit-c741/goal から実行。生成物はここの .lake に限定する。
set -euo pipefail
here=$(realpath "$(dirname "$0")")
src=$(realpath "$here/../stageB")
out="$PWD/.lake/build/dotprobe"
snapshot=../notes/handoff/i150-corpus/inputs.json
test "$(git rev-parse HEAD)" = 0829348cef867747503a34097e61e6c4ffbae374
for file in Goal/Spec.lean "$src/Goal/Spec.lean"; do
  test "$(sha256sum "$file" | cut -d ' ' -f1)" = f0aa18598f61ffa80e0d92878eb6a5911d54c4a0e212e102c526f17b9bd13a67
done
test "$(sha256sum "$snapshot" | cut -d ' ' -f1)" = e628858f4233091739051e03427c2dfcaef2473b1542386335aca7b396cbdf38
mkdir -p "$out/StageA"
export LEAN_PATH="$PWD/.lake/build/lib/lean:$out"
modules=(StageA StageA/Saturation StageA/Search Trees Normal Bridge Plain Restrict StageB Lower Reduce Flatten)
for mod in "${modules[@]}"; do
  lean --trust=0 -DwarningAsError=true -R "$src" -o "$out/$mod.olean" -c "$out/$mod.c" "$src/$mod.lean"
done
for mod in Normalize Probe; do
  lean --trust=0 -DwarningAsError=true -R "$here" -o "$out/$mod.olean" -c "$out/$mod.c" "$here/$mod.lean"
done
for mod in Sound Forward Backward Exact; do
  lean --trust=0 -DwarningAsError=true -R "$here" -o "$out/$mod.olean" "$here/$mod.lean"
done
lean --trust=0 -DwarningAsError=true -R "$here" "$here/Emission.lean"
lean --trust=0 -DwarningAsError=true -R "$here" "$here/Audit.lean"
if [[ ${1:-} == check ]]; then exit 0; fi
sources=()
for mod in "${modules[@]}" Normalize Probe; do sources+=("$out/$mod.c"); done
TMPDIR="$out" leanc -O2 -o "$out/probe" "${sources[@]}" .lake/build/ir/Goal/*.c
