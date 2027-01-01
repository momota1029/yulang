#!/usr/bin/env bash
# Reuse the Wasm oracle on the previous 52 cases and 18 new inputs.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
root=$(mktemp -d)
trap 'rm -r -- "$root"' EXIT
trap 'exit 1' HUP INT TERM
export PYTHONDONTWRITEBYTECODE=1
df -h "$root" >&2
bash "$here/../2026-12-31-dense-requests/wasm.sh" "$root/web" "$root/target" >&2
mkdir "$root/extra"
ln -s "$root/web/wasm" "$root/extra/wasm"
python3 -B "$here/../2027-01-01-recurrence-batches/inputs.py" "$root/extra/compare"
python3 -B "$here/inputs.py" "$root"
cp "$root/powers/"* "$root/extra/compare/"
for group in linear helper recursive; do
    python3 -B "$here/../2027-01-01-$group-resume/inputs.py" "$root/$group"
    cp "$root/$group/"* "$root/extra/compare/"
done
sed -e 's/assert.equal(dense, 13)/assert.equal(dense, 0)/' \
    -e 's/assert.equal(files.length, 54)/assert.equal(files.length, 70)/' \
    "$root/web/play.cjs" > "$root/extra/check.cjs"
node "$root/extra/check.cjs" "$root/extra"
# The large decimal is a separate check of the unobserved Wasm register
# path. evaluate_ssa records calls and intentionally retains the transition.
mkdir "$root/million"
cp "$here/../2026-12-30-ssa-adoption/wasm.sh" "$root/million/"
cat >"$root/million/wasm.rs" <<'RS'
use wasm_bindgen::prelude::*;
use yu_core::effect::nominal::syntax::Prelude;
#[wasm_bindgen]
pub fn ordinary(source: &str) -> String {
    let program = Prelude::standard().unwrap().compile_cps_program_at(source.into(), None).unwrap();
    String::from_utf8(program.run(65536).unwrap()).unwrap()
}
RS
cat >"$root/million/play.cjs" <<'JS'
const {ordinary} = require("./wasm/check.js");
const {readFileSync} = require("node:fs");
const read = suffix => readFileSync(__dirname + "/../large/digits1000000." + suffix, "utf8");
const answer = ordinary(read("yu"));
if (answer !== read("out")) throw Error("large Fibonacci mismatch");
console.log("million (Wasm register run), digits", answer.trim().length);
JS
python3 -B "$here/other/fib.py" --oracle "$root/large/digits1000000.out"
bash "$root/million/wasm.sh" "$root/target" "$root/million"
