#!/usr/bin/env bash
# Run in the candidate repository. BASE is the clean comparison tree.
set -euo pipefail
: "${BASE:?}" "${OUT:?}"
[[ $OUT == /* && $BASE == /* ]]
mkdir -p "$OUT/frozen"
export CARGO_TARGET_DIR="$OUT/target" CARGO_BUILD_JOBS=4
src=$(dirname "$0")
git archive 301c0cfdf spec web/playground/examples tests/yulang | tar -x -C "$OUT/frozen"
PYTHONPATH=tools/census python3 -B - "$OUT" <<'PY'
import sys
from pathlib import Path
from check_types_census import extract
out = Path(sys.argv[1])
paths = extract(str(out), migrated=True, source_root=str(out / "frozen"))
assert len(paths) == 610
(out / "paths").write_text("\n".join(paths) + "\n")
PY
build() {
    local label=$1 package=$2
    shift 2
    cargo rustc --offline --locked --release -p "$package" --lib "$@" \
        --message-format=json-render-diagnostics -- -Cmetadata="measure_$label" >"$OUT/$label.json"
    python3 - "$OUT" "$label" "${package//-/_}" <<'PY'
import json, shutil, sys
from pathlib import Path
out, label, name = Path(sys.argv[1]), sys.argv[2], sys.argv[3]
for line in (out / (label + ".json")).read_text().splitlines():
    m = json.loads(line)
    if m["reason"] == "compiler-artifact" and m["target"]["name"] == name:
        lib = next(f for f in m["filenames"] if f.endswith(".rlib"))
        shutil.copyfile(lib, out / ("lib" + label + ".rlib"))
PY
}
(cd "$BASE" && build base yu-core --features syntax)
build next yu-core --features syntax
python3 - "$OUT" <<'PY'
import json, sys
from pathlib import Path
out = Path(sys.argv[1])
dirs = set()
for label in ("base", "next"):
    for line in (out / (label + ".json")).read_text().splitlines():
        m = json.loads(line)
        if m["reason"] != "compiler-artifact":
            continue
        for f in m["filenames"]:
            if f.endswith((".rlib", ".so")):
                dirs.add(Path(f).parent)
            if f.endswith(".rlib") and m["target"]["name"] == "mimalloc":
                mim = f
args = ["-Ldependency=" + str(d) for d in sorted(dirs)] + ["--extern", "mimalloc=" + mim]
(out / "args.rsp").write_text("\n".join(args) + "\n")
PY
rustc --edition 2024 -O "$src/paired.rs" --extern old="$OUT/libbase.rlib" \
    --extern new="$OUT/libnext.rlib" "@$OUT/args.rsp" -o "$OUT/paired"
small=(examples/showcase.yu examples/0*.yu examples/1[0-3]*.yu)
pin=(taskset -c "${CPU:-8}" timeout 45)
CORPUS="$OUT/paths" "${pin[@]}" "$OUT/paired"
EXECUTE=1 "${pin[@]}" "$OUT/paired" "${small[@]}" > "$OUT/results.tsv"
time "${pin[@]}" "$OUT/paired" "${small[@]}" > "$OUT/samples.tsv"
