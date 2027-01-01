#!/usr/bin/env bash
# From the repository root, pass an unused output directory.
set -euo pipefail
ulimit -s 65536
ulimit -c 0
mkdir -- "${1:?output directory}"
out=$(realpath "$1")
here=$(realpath "$(dirname "$0")")
prev="$here/../2027-01-01-print-restore"
d=$(mktemp -d "$out/work.XXXXXXXX")
trap 'rm -r -- "$d"' EXIT
trap 'exit 1' HUP INT TERM
unset YUAMI_STANDARD_HEADERS YUAMI_BUILD_PROFILE YUAMI_CACHE YULANG_CACHE YUMARK_BODY_FONTS YUMARK_FONTS
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1 CARGO_BUILD_JOBS=4
base=8a846fbca5b320ff60b3d28a0d6384eaa638d805
change=6f0c2b20f03bf2edfc4fb2d9ffe1fdac58b49377
mkdir "$d"/{baseline,candidate}
for src in baseline candidate; do git archive "$base" | tar xf - -C "$d/$src"; done
git diff "$change~2" "$change" -- crates/yu-core/src/effect/nominal/syntax/script/host.rs lib/std/yumark/typeset.yu |
    git -C "$d/candidate" apply --no-index -
node web/playground/scripts/yumark-fonts.mjs "$d/fonts"
if [[ -e $d/fonts/STIXTwoMath-Regular.otf ]]; then
    mv "$d/fonts/STIXTwoMath-Regular.otf" "$d/"
fi
test "$(find "$d/fonts" -name '*.otf' | wc -l)" -eq 8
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
        grep '^standard print ' "$out/$version.log" >"$out/$version-records.txt"
    )
done
timeout 160 taskset -c 2 python3 -B "$prev/measure.py" "$d" primary >"$out/primary.csv"
timeout 170 taskset -c 2 python3 -B "$here/custom.py" "$d" >"$out/custom.csv"
timeout 110 taskset -c 0 python3 -B "$prev/measure.py" "$d" secondary yuami >"$out/secondary.csv"
timeout 70 taskset -c 2 python3 -B "$prev/measure.py" "$d" embedded >"$out/embedded.csv"
mkdir "$out/quiet" "$d/quiet"
ln -s "$d/fonts" "$d/yuami-before" "$d/yuami-after" "$d/quiet/"
timeout 85 taskset -c 2 python3 -B "$prev/measure.py" "$d/quiet" primary >"$out/quiet/primary.csv"
timeout 100 taskset -c 2 python3 -B "$here/custom.py" "$d/quiet" >"$out/quiet/custom.csv"
python3 -B "$here/summary.py" "$out"/{primary,custom,secondary,embedded}.csv "$out"/quiet/{primary,custom}.csv
python3 -B "$here/paired.py" "$out"
if [[ ${INSTRUCTIONS:-0} == 1 ]]; then
    timeout 305 taskset -c 4 bash "$here/instructions.sh" "$d" >"$out/ir.tsv"
fi
bash "$prev/check-bundled.sh" "$d/target-after" "$d"
mkdir "$d/exact"
(
    cd "$d/exact"
    ln -s ../yuami-before base
    ln -s ../yuami-after compact
    ln -s ../input input
    ln -s ../fonts fonts
)
(cd "$d/baseline" && timeout 220 bash notes/verification/2027-01-01-math-expansion/check.sh "$d/exact") >"$out/exact.tsv"
python3 -B "$here/check.py" "$d" >"$out/extra.tsv"
if [[ ${PROFILE:-0} == 1 ]]; then
    for version in before after; do
        bash "$here/profile.sh" "$d" "$version"
        cp "$d"/"$version"-{paper,math}-{cold,same}.txt "$out/"
    done
fi
if [[ ${COUNTS:-0} == 1 ]]; then
    for version in before after; do
        if [[ $version == before ]]; then src=baseline; else src=candidate; fi
        python3 -B "$here/instrument.py" "$d/$src"
        (
            cd "$d/$src"
            export CARGO_TARGET_DIR="$d/probe" CARGO_PROFILE_DEV_DEBUG=0
            cargo build --locked -j3 -p yu-core --features syntax,pdf --bin yuami
            export YUMARK_FONTS="$d/fonts" SOURCE_DATE_EPOCH=1800000000 XDG_CACHE_HOME="$d/cache-$version"
            mkdir -m700 "$XDG_CACHE_HOME"
            cd "$d/input/math"
            timeout 125 taskset -c 2 "$CARGO_TARGET_DIR/debug/yuami" article.yu -o "$d/probe-$version.pdf" 2>"$out/report-$version.txt"
        )
        python3 -B "$here/count.py" "$d/$src" "$out/report-$version.txt" >"$out/$version.tsv"
    done
    cmp "$d/probe-before.pdf" "$d/probe-after.pdf"
fi
