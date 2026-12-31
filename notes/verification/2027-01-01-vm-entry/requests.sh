#!/usr/bin/env bash
# Count heap requests for a fresh Program. Use the ordinary host output buffer.
set -euo pipefail
notes=$(realpath "$(dirname "$0")/..")
d=$(realpath "$1")
v=$2
out=$(realpath "$3")
sed -e '/for _ in 0\.\.16 {/,/^                }$/d' \
    -e 's/let expected = p.observe(DEPTH).unwrap().0;/let expected = fs::read(path.with_extension("out")).unwrap();/' \
    -e 's/let output = p.run(DEPTH).unwrap();/let mut output = Vec::new(); p.run_with_args(\&mut output, DEPTH, yu_core::effect::nominal::syntax::script::Host::Native, \&[]).unwrap();/' \
    "$notes/2026-12-31-node-storage/alloc.rs" >"$d/requests.rs"
bash "$notes/2026-12-29-word-counts/link.sh" "$d/requests.rs" "$d/plain/target/release" "$d/alloc-$v"
for suite in cases paths/cases ranges repeated; do
    file=${suite%%/*}
    "$d/alloc-$v" "$d/$suite/"*.yu >"$out/$file-$v.tsv"
done
