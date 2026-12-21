#!/usr/bin/env bash
# From the candidate tree, with two comparison trees and a fresh output directory.
set -euo pipefail
: "${BASE:?}" "${PREV:?}" "${OUT:?}"
[[ $BASE == /* && $PREV == /* && $OUT == /* ]]
mkdir -p "$OUT"
export CARGO_TARGET_DIR="$OUT/target" CARGO_BUILD_JOBS=4
src=$(dirname "$0")

build() {
    cargo rustc --release --locked --offline -p yu-core --features syntax --lib \
        --message-format=json-render-diagnostics -- -Cmetadata="measure_$1" >"$OUT/$1.json"
    python3 - "$OUT" "$1" <<'PY'
import json, shutil, sys
from pathlib import Path
out, label = Path(sys.argv[1]), sys.argv[2]
dirs = set()
for line in (out / (label + ".json")).read_text().splitlines():
    msg = json.loads(line)
    if msg["reason"] != "compiler-artifact":
        continue
    for f in msg["filenames"]:
        if not f.endswith((".rlib", ".so")):
            continue
        dirs.add(Path(f).parent)
        if msg["target"]["name"] in ("yu_core", "mimalloc"):
            name = label if msg["target"]["name"] == "yu_core" else "mimalloc"
            shutil.copyfile(f, out / ("lib" + name + ".rlib"))
with (out / "dirs").open("a") as file:
    for path in dirs:
        print("-Ldependency=" + str(path), file=file)
PY
}

: >"$OUT/dirs"
(cd "$PREV" && build prev)
(cd "$BASE" && RUSTC_WORKSPACE_WRAPPER=/usr/bin/env build base)
build next
sort -u "$OUT/dirs" >"$OUT/args.rsp"
driver=(rustc --edition 2024 -O "@$OUT/args.rsp" --extern mimalloc="$OUT/libmimalloc.rlib")
"${driver[@]}" "$src/tri.rs" -o "$OUT/tri" --extern base="$OUT/libbase.rlib" \
    --extern prev="$OUT/libprev.rlib" --extern next="$OUT/libnext.rlib"
"${driver[@]}" "$src/paired.rs" --cfg counts -o "$OUT/check" \
    --extern old="$OUT/libbase.rlib" --extern new="$OUT/libnext.rlib"
small=(examples/showcase.yu examples/0*.yu examples/1[0-3]*.yu)
pin=(taskset -c "${CPU:-8}" timeout 45)
time "${pin[@]}" "$OUT/tri" "${small[@]}" >"$OUT/tri.tsv"
time "${pin[@]}" "$OUT/check" "${small[@]}" >"$OUT/alloc-next.tsv"
