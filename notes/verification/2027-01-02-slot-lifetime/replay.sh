#!/usr/bin/env bash
# From the repository root. All builds and cache files go into a new directory.
set -euo pipefail
ulimit -c 0
ulimit -s 65536
mkdir -- "${1:?unused output directory}"
out=$(realpath "$1")
here=$(realpath "$(dirname "$0")")
d=$(mktemp -d "$out/work.XXXXXXXX")
trap 'rm -r -- "$d"' EXIT
trap 'exit 1' HUP INT TERM
unset LONG_CASES RESTART YUMARK_FONTS YUMARK_BODY_FONTS YUAMI_STANDARD_HEADERS YUAMI_BUILD_PROFILE
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1 YUAMI_CACHE=off YULANG_CACHE=off
base=3ba0735159dfe9ada70ed7be7c8e211efcb28425
last=notes/verification/2027-01-01-vm-literals
prior=notes/verification/2027-01-02-private-writes
winner=guard
mkdir "$d/src"
git archive "$base" | tar xf - -C "$d/src"
cd "$d/src"
export GIT_CEILING_DIRECTORIES="$d"
node web/playground/scripts/yumark-fonts.mjs "$d/fonts"
if [[ -e "$d/fonts/STIXTwoMath-Regular.otf" ]]; then mv "$d/fonts/STIXTwoMath-Regular.otf" "$d"; fi
test "$(find "$d/fonts" -name '*.otf' | wc -l)" -eq 8
python3 -B "$last/../2027-01-01-source-and-print/inputs.py" "$d/input"
python3 -B "$prior/orders.py" "$last"

export CARGO_TARGET_DIR="$d/build"
for v in before bit guard bool; do
    if [[ "$v" != before ]]; then git apply --no-index --unidiff-zero "$here/$v.diff"; fi
    cargo build -j7 --release --locked -p yu-core --features syntax,pdf --bin yuami
    cp "$d/build/release/yuami" "$d/$v"
    bash "$last/link.sh" "$d/build/release" "$d/worker-$v"
    if [[ "$v" != before ]]; then git apply -R --no-index --unidiff-zero "$here/$v.diff"; fi
done
for v in bit guard bool; do
    taskset -c 8 python3 -B "$last/bench.py" "$d" 3 before "$v" >"$out/$v.csv"
done
taskset -c 8 python3 -B "$last/bench.py" "$d" 60 before bit guard >"$out/compare.csv"
taskset -c 8 python3 -B "$last/bench.py" "$d" 96 before bit guard bool >"$out/four.csv"
taskset -c 8 python3 -B "$last/bench.py" "$d" 128 before "$winner" >"$out/confirm.csv"
taskset -c 8 python3 -B "$last/cli.py" "$d" cli 3 before "$winner" >"$out/cli.csv"
RESTART=1 taskset -c 8 python3 -B "$last/cli.py" "$d" cli 15 before "$winner" >"$out/restart.csv"
python3 -B "$last/summary.py" "$out"/*.csv

export SOURCE_DATE_EPOCH=1800000000 YUMARK_FONTS="$d/fonts"
if [[ ${INSTRUCTIONS:-0} == 1 ]]; then
    for v in before bit guard bool; do
        (
            cd "$d/input/math"
            export XDG_CACHE_HOME="$d/profile-$v"
            mkdir -m700 "$XDG_CACHE_HOME"
            unset YUAMI_CACHE YULANG_CACHE
            taskset -c 8 "$d/$v" article.yu -o "$d/$v-math.pdf"
            cache=("$XDG_CACHE_HOME"/yulang/checked/*.yuc)
            test -f "${cache[0]}"
            touch -d @1000000000 "${cache[0]}"
        )
        taskset -c 4 bash "$last/ir.sh" "$d" "$v" | sed 's/[[:space:]]*$//' >>"$out/ir.txt"
    done
fi

ln -s before "$d/yuami-before"
ln -s "$winner" "$d/yuami-after"
mkdir "$d/exact"
(
    cd "$d/exact"
    ln -s ../before base
    ln -s "../$winner" compact
    ln -s ../input input
    ln -s ../fonts fonts
)
bash notes/verification/2027-01-01-math-expansion/check.sh "$d/exact" >"$out/exact.tsv"
python3 -B notes/verification/2027-01-01-math-and-writers/check.py "$d" >"$out/extra.tsv"

if [[ ${COUNTS:-0} == 1 ]]; then
    export CARGO_TARGET_DIR="$d/diagnostic" CARGO_PROFILE_DEV_DEBUG=0
    for v in before "$winner"; do
        if [[ "$v" == before ]]; then
            cp -r "$d/src" "$d/probe"
            python3 -B "$here/probe.py" "$d/probe"
            counts=counts
            effects=observed
        else
            # Refresh the changed and instrumented sources.
            (cd "$d/src"; git apply --no-index --unidiff-zero "$here/$winner.diff")
            for path in recursive/branch/{numbers.rs,vm.rs,vm/select.rs}; do
                cp "crates/yu-core/src/$path" "$d/probe/crates/yu-core/src/$path"
            done
            python3 -B "$here/probe.py" "$d/probe"
            counts=after
            effects=after-effects
        fi
        (cd "$d/probe"; cargo build --locked -j5 -p yu-core --features syntax,pdf --bin yuami)
        bash "$prior/count.sh" "$d" >"$out/$counts.txt"
        bash "$prior/effects.sh" "$d" diagnostic/debug/yuami >"$out/$effects.txt"
        bash "$prior/effects.sh" "$d" before bit guard bool
        for file in "$d"/*-count.{out,pdf}; do
            if [[ "$v" == before ]]; then cp "$file" "$file.old"; else cmp "$file" "$file.old"; fi
        done
    done
fi
