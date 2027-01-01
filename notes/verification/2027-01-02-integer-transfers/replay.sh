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
base=e53c651d37d3ebb39eaecb4bfb91368079ce7074
last=notes/verification/2027-01-01-vm-literals
prior=notes/verification/2027-01-02-private-writes
candidate=direct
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
for v in before zero block word inline direct; do
    if [[ "$v" != before ]]; then git apply --no-index --unidiff-zero "$here/$v.diff"; fi
    cargo build -j7 --release --locked -p yu-core --features syntax,pdf --bin yuami
    cp "$d/build/release/yuami" "$d/$v"
    bash "$last/link.sh" "$d/build/release" "$d/worker-$v"
    if [[ "$v" != before ]]; then git apply -R --no-index --unidiff-zero "$here/$v.diff"; fi
done
for v in zero block word; do
    taskset -c 8 python3 -B "$last/bench.py" "$d" 3 before "$v" >"$out/$v.csv"
done
taskset -c 8 python3 -B "$last/bench.py" "$d" 96 before zero block word >"$out/four.csv"
taskset -c 8 python3 -B "$last/bench.py" "$d" 120 before zero block >"$out/confirm.csv"
taskset -c 8 python3 -B "$last/bench.py" "$d" 3 before inline >"$out/inline.csv"
taskset -c 8 python3 -B "$last/bench.py" "$d" 128 before inline >"$out/pair.csv"
taskset -c 8 python3 -B "$last/bench.py" "$d" 3 before direct >"$out/direct.csv"
taskset -c 8 python3 -B "$last/bench.py" "$d" 128 before direct >"$out/decision.csv"
taskset -c 8 python3 -B "$last/cli.py" "$d" cli 3 before "$candidate" >"$out/cli.csv"
python3 -B "$last/summary.py" "$out"/*.csv
python3 -B "$here/audit.py" "$out"

export SOURCE_DATE_EPOCH=1800000000 YUMARK_FONTS="$d/fonts"
if [[ ${INSTRUCTIONS:-0} == 1 ]]; then
    for v in before zero block word inline direct; do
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
    taskset -c 4 bash "$here/branches.sh" "$d" before zero block direct | sed 's/[[:space:]]*$//' >"$out/branches.txt"
fi

ln -s before "$d/yuami-before"
ln -s "$candidate" "$d/yuami-after"
mkdir "$d/exact"
(
    cd "$d/exact"
    ln -s ../before base
    ln -s "../$candidate" compact
    ln -s ../input input
    ln -s ../fonts fonts
)
bash notes/verification/2027-01-01-math-expansion/check.sh "$d/exact" >"$out/exact.tsv"
python3 -B notes/verification/2027-01-01-math-and-writers/check.py "$d" >"$out/extra.tsv"

if [[ ${COUNTS:-0} == 1 ]]; then
    export CARGO_TARGET_DIR="$d/diagnostic" CARGO_PROFILE_DEV_DEBUG=0
    cp -r "$d/src" "$d/probe"
    for v in before block word; do
        if [[ "$v" != before ]]; then git apply --no-index --unidiff-zero "$here/$v.diff"; fi
        for path in recursive/branch/vm{.rs,/select.rs,/choices.rs,/lists.rs}; do
            cp "crates/yu-core/src/$path" "$d/probe/crates/yu-core/src/$path"
        done
        if [[ "$v" != before ]]; then git apply -R --no-index --unidiff-zero "$here/$v.diff"; fi
        case "$v" in
            before) counts=counts; effects=effects;;
            block) counts=after; effects=after-effects;;
            word) counts=word-counts; effects=word-effects;;
        esac
        python3 -B "$here/probe.py" "$d/probe"
        (cd "$d/probe"; cargo build --locked -j5 -p yu-core --features syntax,pdf --bin yuami)
        bash "$prior/count.sh" "$d" >"$out/$counts.txt"
        bash "$prior/effects.sh" "$d" diagnostic/debug/yuami >"$out/$effects.txt"
        bash "$prior/effects.sh" "$d" before zero block word inline direct
        for file in "$d"/*-count.{out,pdf}; do
            if [[ "$v" == before ]]; then cp "$file" "$file.old"; else cmp "$file" "$file.old"; fi
        done
        if [[ "$v" != before ]]; then
            diff "$out/counts.txt" <(grep -v '^integer_clones' "$out/$counts.txt")
            diff "$out/effects.txt" <(grep -v '^integer_clones' "$out/$effects.txt")
        fi
    done
fi
