#!/usr/bin/env bash
# Inspect where a read-heavy loop first requests dense storage.
set -euo pipefail
d=$(realpath "$1")
out=$(realpath "$2")
cpu=$3
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
log=$d/read-jit
timeout 140 taskset -c "$cpu" valgrind --quiet --tool=callgrind \
    --callgrind-out-file="$log.ir" "$d/count-jit" "$d/cases/read.yu" >"$log.answer"
cmp "$log.answer" "$d/cases/read.out"
callgrind_annotate --inclusive=yes --tree=both --auto=no --threshold=100 "$log.ir" >"$log.txt"
printf 'caller\tcallee\tinclusive\n' >"$out/read.tsv"
awk '
    / [*] / {
        gsub(",", "", $1)
        if ($0 ~ /::stateful::memory::Column>::bind /) k = "stateful::Column::bind"
        else if ($0 ~ /::value::V>::writable_words /) k = "V::writable_words"
        else if ($0 ~ /::fill::Fill>::take_words /) k = "Fill::take_words"
        else if ($0 ~ /::ssa::memory::Buffer>::materialize /) k = "ssa::Buffer::materialize"
        else if ($0 ~ /::value::V>::copy_int_words /) k = "V::copy_int_words"
        else if ($0 ~ /::ssa::portable::run /) k = "ssa::portable::run"
        else k = ""
    }
    k != "" && / > / {
        gsub(",", "", $1)
        if ($0 ~ /::value::V>::writable_words /) target = "V::writable_words"
        else if ($0 ~ /::fill::Fill>::take_words /) target = "Fill::take_words"
        else if ($0 ~ /::ssa::memory::Buffer>::materialize /) target = "ssa::Buffer::materialize"
        else if ($0 ~ /::value::V>::copy_int_words /) target = "V::copy_int_words"
        else if ($0 ~ /:__memcpy/ && k == "V::copy_int_words") target = "memcpy"
        else next
        printf "%s\t%s\t%s\n", k, target, $1
    }
' "$log.txt" >>"$out/read.tsv"
