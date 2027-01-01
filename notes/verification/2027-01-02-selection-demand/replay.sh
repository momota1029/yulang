#!/usr/bin/env bash
# Run from the repository root. The two workers use the same checkout base.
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
base=73181b636494b48a81826a41d3d22854161b2521
revision=9d789c88639dfd570caeb5ffc9391fed1e60f800
last=notes/verification/2027-01-01-vm-literals
prior=notes/verification/2027-01-02-private-writes
script=crates/yu-core/src/effect/nominal/syntax/script
vm=crates/yu-core/src/recursive/branch/vm
prod=("$script/expression.rs" "$script/control.rs" "$script/control/product_join.rs" "$vm/select.rs" "$vm/select/rows.rs")
mkdir "$d/src"
git archive "$base" | tar xf - -C "$d/src"
git archive "$revision" "${prod[@]}" > "$d/changes.tar"
cd "$d/src"
export GIT_CEILING_DIRECTORIES="$d"
node web/playground/scripts/yumark-fonts.mjs "$d/fonts"
if [[ -e "$d/fonts/STIXTwoMath-Regular.otf" ]]; then mv "$d/fonts/STIXTwoMath-Regular.otf" "$d"; fi
test "$(find "$d/fonts" -name '*.otf' | wc -l)" -eq 8
python3 -B "$last/../2027-01-01-source-and-print/inputs.py" "$d/input"
python3 -B "$prior/orders.py" "$last"

if [[ ${COUNTS:-0} == 1 ]]; then
    export CARGO_TARGET_DIR="$d/diagnostic" CARGO_PROFILE_DEV_DEBUG=0
    mkdir "$d/probe"
    for pass in counts chains after; do
        cp -r "$d/src/." "$d/probe/"
        if [[ $pass == after ]]; then tar xf "$d/changes.tar" -C "$d/probe"; fi
        case "$pass" in
            counts) python3 -B "$here/probe.py" "$d/probe";;
            chains)
                python3 -B "$here/chains.py" "$d/probe"
                python3 -B "$here/origins.py" "$d/probe";;
            after) python3 -B "$here/after.py" "$d/probe";;
        esac
        (cd "$d/probe"; cargo build --locked -j5 -p yu-core --features syntax,pdf --bin yuami)
        bash "$prior/count.sh" "$d" >"$d/raw"
        if [[ $pass == chains ]]; then
            grep -v '^range ' "$d/raw" | python3 -B "$here/edges.py" >"$out/edges.txt"
            python3 -B "$here/shapes.py" <"$d/raw" >"$out/shapes.txt"
        else
            cp "$d/raw" "$out/$pass.txt"
            effects=effects
            if [[ $pass == after ]]; then effects=after-effects; fi
            bash "$prior/effects.sh" "$d" diagnostic/debug/yuami >"$out/$effects.txt"
        fi
        for file in "$d"/*-count.{out,pdf}; do
            if [[ "$pass" == counts ]]; then cp "$file" "$file.old"; else cmp "$file" "$file.old"; fi
        done
    done
    unset CARGO_PROFILE_DEV_DEBUG
fi

export CARGO_TARGET_DIR="$d/build"
for v in before final; do
    if [[ $v == final ]]; then tar xf "$d/changes.tar"; touch "${prod[@]}"; fi
    cargo build -j7 --release --locked -p yu-core --features syntax,pdf --bin yuami
    cp "$d/build/release/yuami" "$d/$v"
    bash "$last/link.sh" "$d/build/release" "$d/worker-$v"
done
taskset -c 8 python3 -B "$last/bench.py" "$d" 3 before final >"$out/quick.csv"
taskset -c 8 python3 -B "$last/bench.py" "$d" 96 before final >"$out/confirm.csv"
LONG_CASES=1 taskset -c 8 python3 -B "$last/bench.py" "$d" 24 before final >"$out/long.csv"
taskset -c 8 python3 -B "$last/cli.py" "$d" cli 3 before final >"$out/cli.csv"
RESTART=1 taskset -c 8 python3 -B "$last/cli.py" "$d" cli 15 before final >"$out/restart.csv"
taskset -c 8 python3 -B "$last/bench.py" "$d" 96 final before >"$out/reverse.csv"
python3 -B "$here/cold.py" "$last/cli.py"
taskset -c 8 python3 -B "$last/cli.py" "$d" cold 4 final before >"$out/cold.csv"
python3 -B "$last/summary.py" "$out"/*.csv
python3 -B "$here/audit.py" "$out"
python3 -B "$here/cases.py" "$d" before final

export SOURCE_DATE_EPOCH=1800000000 YUMARK_FONTS="$d/fonts"
if [[ ${INSTRUCTIONS:-0} == 1 ]]; then
    for v in before final; do
        (
            cd "$d/input/math"
            export XDG_CACHE_HOME="$d/profile-$v"
            mkdir -m700 "$XDG_CACHE_HOME"
            unset YUAMI_CACHE YULANG_CACHE
            taskset -c 8 "$d/$v" article.yu -o "$d/$v-math.pdf"
            cmp "$d/$v-math.pdf" "$d/before-math.pdf"
            cache=("$XDG_CACHE_HOME"/yulang/checked/*.yuc)
            test -f "${cache[0]}"
            touch -d @1000000000 "${cache[0]}"
        )
        taskset -c 4 bash "$last/ir.sh" "$d" "$v" | sed 's/[[:space:]]*$//' >>"$out/ir.txt"
    done
fi

ln -s before "$d/yuami-before"
ln -s final "$d/yuami-after"
mkdir "$d/exact"
(
    cd "$d/exact"
    ln -s ../before base
    ln -s ../final compact
    ln -s ../input input
    ln -s ../fonts fonts
)
bash notes/verification/2027-01-01-math-expansion/check.sh "$d/exact" >"$out/exact.tsv"
python3 -B notes/verification/2027-01-01-math-and-writers/check.py "$d" >"$out/extra.tsv"
