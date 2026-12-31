#!/usr/bin/env bash
# Run in a checkout with the benchmark commits. Supply an unused directory.
set -euo pipefail
ulimit -c 0
ulimit -s 65536
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
mkdir "$1"
out=$(realpath "$1")
cpu=$2
here=$(realpath "$(dirname "$0")")
notes=$here/..
prior=$notes/2026-12-31-portable-dispatch
first=$notes/2026-12-31-first-traversal
hand=$notes/2026-12-31-loop-handoff
ordered=$notes/2026-12-31-ordered-stores
link=$notes/2026-12-29-word-counts/link.sh
d=$(mktemp -d "$out/work.XXXXXXXX")
trap 'rm -r -- "$d"' EXIT
trap 'exit 1' HUP INT TERM

mkdir "$d/control" "$d/plain"
cp "$notes/2026-12-31-call-windows"/daily/*.yu "$notes/2026-12-30-ssa-callbacks"/daily/{bank,log,wordcount}.yu "$d/control/"
python3 -B "$notes/2026-12-31-loop-memory/cases.py" prepare "$d"
python3 -B "$ordered/cases_multi.py" prepare "$d"
python3 -B "$notes/2026-12-31-short-entry/reentry.py" prepare "$d/reentry"
python3 -B "$prior/paths.py" prepare "$d/paths"
bash "$prior/layout.sh" "$d"
python3 -B "$here/ranges.py" prepare "$d"
ln -s "$d/ranges" "$d/plain/ranges"
sed -e '/for _ in 0\.\.16 {/,/^                }$/d' \
    -e 's/let expected = p.observe(DEPTH).unwrap().0;/let expected = fs::read(path.with_extension("out")).unwrap();/' \
    "$notes/2026-12-31-node-storage/alloc.rs" >"$d/requests.rs"
sed 's/for _ in 0\.\.16 {/for _ in 0..111 {/' "$hand/steps.rs" >"$d/after.rs"
if [[ ${3:-final} == inputs ]]; then
    cp -R "$d"/{cases,control,ranges,after.rs,requests.rs} "$out"
    mkdir "$out/paths"
    cp -R "$d/paths/cases" "$out/paths/"
    exit 0
fi

base=1f74072ae9fc22a07aaccf3ab3d69bdb76987fb9
case ${3:-final} in
    initial|second) candidate=68b93cf9c753bc491a2781a3fca4f40ba37e239d ;;
    third) candidate=7b15fd4ed67e0ea55d6fe4016021be5f07e53c19 ;;
    final) candidate=c455204fd5e62cf5fd7604b159fa1affccca392f ;;
    fifth) candidate=2a692e3739470b7b084369a40aee9c0a949023a2 ;;
    fourth) candidate=be73e0f56594ffc304861775782261de4c55f35f ;;
    *) exit 2 ;;
esac
program=crates/yu-core/src/effect/nominal/syntax/script/cps/program
mkdir "$d/src"
git archive "$base" | tar xf - -C "$d/src"
for version in base jit; do
    if [[ $version == jit ]]; then
        if [[ ${3:-final} == initial ]]; then
            git archive "$candidate" -- "$program.rs" "$program/value/render.rs" | tar xf - -C "$d/src"
            sed -i '/#\[inline(always)\]/{N; /fn read_at(\|fn write(/s/inline(always)/inline(never)/;}' \
                "$d/src/$program/machine.rs"
        else
            mapfile -t paths < <(git diff --name-only "$base" "$candidate" -- "$program.rs" "$program/")
            git archive "$candidate" -- "${paths[@]}" | tar xf - -C "$d/src"
        fi
    fi
    for mode in jit plain; do
        root=$d
        features=syntax,pdf,jit
        if [[ $mode == plain ]]; then root=$d/plain; features=syntax,pdf; fi
        export CARGO_TARGET_DIR=$root/target
        bin=$CARGO_TARGET_DIR/release
        (
            cd "$d/src"
            if [[ $version == jit ]]; then cargo clean --release --locked -p yu-core; fi
            cargo build --release --locked -p yu-core -j5 --features "$features" --lib
        ) >"$out/$mode-$version.log" 2>&1
        bash "$first/cold-link.sh" "$bin" "$root/run-cold-$version"
        bash "$notes/2026-12-30-map-and-text/link.sh" "$bin" "$root/run-$version"
        bash "$link" "$d/after.rs" "$bin" "$root/after-$version"
        "$root/after-$version" "$d/paths/cases/"*.yu >"$out/after-$mode-$version.tsv"
        cmp "$out/after-$mode-$version.tsv" "$prior/after-jit.tsv"
        if [[ $mode == plain ]]; then
            if [[ ${3:-final} == final || ${3:-final} == fifth || ${3:-final} == fourth ]]; then
                mkdir -p "$out/plain"
                bash "$here/concat.sh" "$root" "$cpu" "$root/run-$version" knapsack 1180 >"$out/plain/knapsack-$version.tsv"
            fi
            continue
        fi
        bash "$here/trace.sh" "$d" "$cpu" "$version" >"$out/trace-$version.tsv"
        python3 -B "$here/local.py" "$d/trace-$version" >"$out/local-$version.tsv"
        bash "$here/concat.sh" "$d" "$cpu" "$root/run-$version" >"$out/concat-$version.tsv"
        for name in steps requests; do
            src=$hand/steps.rs
            if [[ $name == requests ]]; then src=$d/requests.rs; fi
            bash "$link" "$src" "$bin" "$d/$name-$version"
            "$d/$name-$version" "$d/cases/"*.yu >"$out/$name-$version.tsv"
        done
        if [[ $version == base && -n ${4:-} ]]; then
            bash "$here/probe.sh" "$d" "$cpu"
            mkdir "$out/probe"
            cp "$d/probe/"*.csv "$d/probe/meter.tsv" "$out/probe"
            python3 -B "$here/probe.py" "$out/probe/"*.csv >"$out/probe/summary.txt"
            bash "$here/icache/run.sh" "$d" "$4" "$out/icache"
        fi
    done
done
cmp "$out/steps-base.tsv" "$out/steps-jit.tsv"
cmp <(cut -f1,8 "$out/requests-base.tsv") <(cut -f1,8 "$out/requests-jit.tsv")
bash "$here/compare.sh" "$d" "$out" "$cpu"
python3 -B "$here/summary.py" "$out" >"$out/summary.tsv"
case ${3:-final} in
    final|fifth|fourth|third) bash "$here/ranges.sh" "$d" "$out" "$cpu" ;;
esac
if [[ -n ${4:-} && ( ${3:-final} == final || ${3:-final} == fifth || ${3:-final} == fourth ) ]]; then
    bash "$here/confirm.sh" "$d" "$out/confirm" "$4"
fi
if [[ ${5:-} == previous ]]; then
    for step in prepare jit plain; do bash "$here/previous.sh" "$d" "$step"; done
    bash "$here/previous.sh" "$d" compare "$out/previous" "$cpu"
fi
if [[ ${5:-} == previous && -n ${4:-} && ( ${3:-final} == final || ${3:-final} == fifth || ${3:-final} == fourth ) ]]; then
    python3 -B "$here/cohorts.py" "$out" >"$out/cohorts.tsv"
fi
