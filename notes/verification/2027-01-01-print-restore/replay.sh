#!/usr/bin/env bash
# From the repository root, pass an unused output directory.
set -euo pipefail
ulimit -s 65536
ulimit -c 0
mkdir -- "${1:?output directory}"
out=$(realpath "$1")
here=$(realpath "$(dirname "$0")")
d=$(mktemp -d "$out/work.XXXXXXXX")
trap 'rm -r -- "$d"' EXIT
trap 'exit 1' HUP INT TERM
unset YUAMI_STANDARD_HEADERS YUAMI_BUILD_PROFILE YUAMI_CACHE YULANG_CACHE YUMARK_BODY_FONTS
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1 CARGO_BUILD_JOBS=4
base=0535e0d5c770d1c2b52607e03a351e55a1805132
change=ec4f510a2c86e8f67dc657c4ef1a85caa2cbf762
mkdir "$d"/{baseline,candidate}
for src in baseline candidate; do git archive "$base" | tar xf - -C "$d/$src"; done
git diff "$change~3" "$change" -- crates/yu-core/src | git -C "$d/candidate" apply --no-index -
unset YUMARK_FONTS
node web/playground/scripts/yumark-fonts.mjs "$d/fonts"
if [[ -e $d/fonts/STIXTwoMath-Regular.otf ]]; then
    mv "$d/fonts/STIXTwoMath-Regular.otf" "$d/"
fi
test "$(find "$d/fonts" -name '*.otf'|wc -l)" -eq 8
python3 -B "$here/../2027-01-01-source-and-print/inputs.py" "$d/input"
for version in before after; do
    if [[ $version == before ]]; then src=baseline; else src=candidate; fi
    (
        cd "$d/$src"
        export CARGO_TARGET_DIR="$d/target-$version"
        cargo build --locked --release -p yu-core --features syntax,pdf --bin yuami --example standard_headers
        cp "$CARGO_TARGET_DIR/release/yuami" "$d/yuami-$version"
        export YUAMI_STANDARD_HEADERS="$d/$version.headers"
        bash scripts/release/build-checked.sh --bin yulang >"$out/$version.log" 2>&1
        cp "$CARGO_TARGET_DIR/release/yuami" "$d/full-$version"
    )
done
timeout 182 taskset -c 2 python3 -B "$here/measure.py" "$d" primary >"$out/primary.csv"
timeout 182 taskset -c 0 python3 -B "$here/measure.py" "$d" secondary yuami >"$out/secondary.csv"
timeout 90 taskset -c 2 python3 -B "$here/measure.py" "$d" embedded >"$out/embedded.csv"
for file in primary secondary embedded; do python3 -B "$here/summary.py" "$out/$file.csv"; done
python3 -B "$here/tapes.py" "$d" >"$out/tapes.tsv"
bash "$here/upgrade.sh" "$d"
bash "$here/check-bundled.sh" "$d/target-after" "$d"
mkdir "$d/exact"
(
    cd "$d/exact"
    ln -s ../yuami-before base
    ln -s ../yuami-after compact
    ln -s ../input input
    ln -s ../fonts fonts
)
(cd "$d/baseline" && timeout 220 bash notes/verification/2027-01-01-math-expansion/check.sh "$d/exact") >"$out/exact.tsv"
if [[ ${PROFILE:-0} == 1 ]]; then
    bash "$here/profile.sh" "$d"
    cp "$d"/profile/*.txt "$out/"
fi
if [[ ${INVENTORY:-0} == 1 ]]; then
    cd "$d/baseline"
    python3 -B notes/verification/2026-12-30-print-work/instrument.py .
    python3 -B "$here/inventory.py" .
    export CARGO_TARGET_DIR="$d/debug"
    cargo build --locked -p yu-core --features syntax,pdf --bin yuami
    export YUMARK_FONTS="$d/fonts" SOURCE_DATE_EPOCH=1800000000 XDG_CACHE_HOME="$d/probecache"
    mkdir -m700 "$XDG_CACHE_HOME"
    (cd "$d/input/paper" && "$CARGO_TARGET_DIR/debug/yuami" article.yu -o "$d/probe.pdf") 2>"$out/inventory.log"
    grep ^inventory "$out/inventory.log" >"$out/inventory.txt"
fi
