#!/usr/bin/env bash
# Reuse the release libraries built by replay.sh.
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
here=$(realpath "$(dirname "$0")")
v2=${V2:-$HOME/.cache/yuami-bench-2026-12-30/v2}
d=$(realpath "${1:?replay output}")
shift
mkdir -p "$d/folds"
for i in 0 5; do
    { head -25 "$v2/lv/mods.yu"; echo "say: q$i ()"; } > "$d/folds/q$i.yu"
done
echo -e 'program\tbuild\treduce\tcompute\tblocks'
for variant in "$@"; do
    tag=${variant%%=*}
    root=${variant#*=}
    bin=$d/folds/$tag-count
    bash notes/verification/2026-12-29-word-counts/link.sh \
        "$here/../2026-12-30-architecture-trials/count.rs" "$root" "$bin"
    for i in 0 5; do
        target="$d/folds/$tag$i.ir"
        valgrind --quiet --tool=callgrind --callgrind-out-file="$target" \
            "$bin" "$d/folds/q$i.yu" >&2
        callgrind_annotate --auto=no --threshold=99 "$target" >"$target.sum"
        awk -v i="$i" -v tag="$tag" '
            {gsub(/,/, "", $1)}
            /portable::reduce / {r += $1}
            /portable::compute / {c += $1}
            /portable::Workspace>::blocks / {b += $1}
            END {print "q" i "\t" tag "\t" r+0 "\t" c+0 "\t" b+0}
        ' "$target.sum"
    done
done
