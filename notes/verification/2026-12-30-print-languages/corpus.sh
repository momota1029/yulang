# Inputs are a fresh directory, one source tree, a baseline and a candidate bin directory.
set -euo pipefail
out=$1
repo=$2
ulimit -s 65536
mkdir "$out"
export SOURCE_DATE_EPOCH=1800000000
for stage in before fresh same; do
    engine=$4
    if [[ $stage == before ]]; then engine=$3; fi
    cli=$engine/yuami
    cache=$out/storage
    if [[ $stage == before ]]; then cache=$out/old-storage; fi
    export XDG_CACHE_HOME=$cache
    mkdir -m700 -p "$cache"
    unset YUAMI_CACHE YULANG_CACHE
    dest=$out/$stage
    mkdir "$dest"
    if [[ $stage != same ]]; then
        deps=()
        for dir in "$engine"/build/*/*/out "$engine/deps"; do
            [[ ! -d $dir ]] || deps+=(-L "dependency=$dir")
        done
        for name in serde serde_json; do
            path=$(find -L "$engine/build" -name "lib$name-*.rlib" -print -quit)
            if [[ -z $path ]]; then path=$(find -L "$engine/deps" -name "lib$name-*.rlib" -print -quit); fi
            test -n "$path"
            deps+=(--extern "$name=$path")
        done
        rustc --edition=2024 -O --cfg 'feature="pdf"' --cfg 'feature="syntax"' \
            "$repo/crates/yu-core/examples/typeset.rs" "${deps[@]}" \
            --extern "yu_core=$engine/libyu_core.rlib" -o "$out/$stage-typeset"
    fi
    cd "$repo"
    for main in examples/yumark_*/main.yu; do
        key=${main#examples/yumark_}
        key=${key%/main.yu}
        echo "$stage $key"
        pdf=$dest/$key.pdf
        if [[ $key == latex ]]; then pdf=$dest/$key.tex; fi
        if [[ $key == book ]]; then
            "$cli" "$main" -- html >"$dest/book.html"
            "$cli" "$main" -- paper >"$dest/book.paper"
            render=$stage
            if [[ $stage == same ]]; then render=fresh; fi
            "$out/$render-typeset" --pdf "$YUMARK_FONTS/HaranoAjiMincho-Regular.otf" \
                examples/yumark_book/book.json "$pdf" <"$dest/book.paper"
        else
            if [[ $key == layout3 ]]; then
                "$cli" "$main" >"$dest/layout3.json"
                python3 -m json.tool "$dest/layout3.json" >/dev/null
                main=examples/yumark_layout3/paper.yu
            fi
            "$cli" "$main" -o "$pdf" >"$dest/$key.stdout" 2>"$dest/$key.stderr" || {
                head -c 950 "$dest/$key.stderr" >&2
                exit 1
            }
        fi
        if [[ $key == latex ]]; then
            grep -q '^% !TeX' "$pdf"
        else
            test "$(head -c 5 "$pdf")" = %PDF-
        fi
        if [[ $stage != before ]]; then cmp "$pdf" "$out/before/${pdf##*/}"; fi
    done
    if [[ $stage != before ]]; then diff -qr "$out/before" "$dest"; fi
done
cd "$out/before"
printf 'filename\tbytes\tsha256\n' > "$out/outputs.tsv"
for file in *.pdf *.tex *.json *.html *.paper; do
    hash=$(sha256sum "$file" | cut -d' ' -f1)
    printf '%s\t%s\t%s\n' "$file" "$(stat -c %s "$file")" "$hash" >>"$out/outputs.tsv"
done
