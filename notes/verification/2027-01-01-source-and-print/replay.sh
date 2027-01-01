#!/usr/bin/env bash
# Run at the repository root with an unused output directory.
set -euo pipefail
ulimit -s 65536
ulimit -c 0
export PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
unset YULANG_CACHE YUAMI_CACHE YUMARK_BODY_FONTS YUAMI_STANDARD_HEADERS
here=$(realpath "$(dirname "$0")")
mkdir "$1"
out=$(realpath "$1")
d=$(mktemp -d "$out/work.XXXXXXXX")
trap 'rm -r -- "$d"' EXIT
trap 'exit 1' HUP INT TERM
base=d1b850dcbf834eb7db9bb4c8721bceb043a0549e
change=8d3b6a53917acc0dc876821f4949e044bfb17cf8
mkdir "$d"/{baseline,candidate}
for tree in baseline candidate; do
    git archive "$base" | tar xf - -C "$d/$tree"
done
git diff "$change~3" "$change" -- crates/yu-syntax/src crates/yu-core/examples/math_pdf |
    git -C "$d/candidate" apply --no-index -
python3 -B "$here/inputs.py" "$d/input"
node web/playground/scripts/yumark-fonts.mjs "$d/fonts"
rm -f "$d/fonts/STIXTwoMath-Regular.otf"
test "$(find "$d/fonts" -name '*.otf' | wc -l)" -eq 8
for tree in baseline candidate; do
    if [[ $tree == baseline ]]; then v=old; name=before; else v=new; name=after; fi
    (
        cd "$d/$tree"
        export CARGO_TARGET_DIR="$d/parsing-$v"
        cargo build --locked -j3 --release -p yu-syntax
        bin="$CARGO_TARGET_DIR/release"
        lib=(-L "dependency=$bin/deps")
        for libdir in "$bin"/build/*/*/out; do lib+=(-L "dependency=$libdir"); done
        rustc --edition 2024 -C opt-level=3 -C force-frame-pointers=yes "$here/parse.rs" \
            --extern "yu_syntax=$bin/libyu_syntax.rlib" "${lib[@]}" -o "$d/parse-$v"
        export CARGO_TARGET_DIR="$d/$name"
        cargo build --locked -j5 --release -p yu-core --features syntax,pdf --bin yuami
        cp "$CARGO_TARGET_DIR/release/yuami" "$d/yuami-$name"
    )
done
bash "$here/check.sh" "$d" >"$out/check.log"
for cpu in 2 0; do
    timeout 98 bash "$here/parse.sh" "$d" "$cpu" >"$out/parse-$cpu.tsv"
done
timeout 360 taskset -c 2 python3 -B "$here/print.py" "$d" >"$out/print.csv"
timeout 50 taskset -c 0 python3 -B "$here/print.py" "$d" reuse >"$out/reuse.csv"
mkdir "$d/exact"
(
    cd "$d/exact"
    ln -s ../yuami-before base
    ln -s ../yuami-after compact
    ln -s ../input input
    ln -s ../fonts fonts
)
(cd "$d/baseline" && bash notes/verification/2027-01-01-math-expansion/check.sh "$d/exact") >"$out/exact.tsv"
