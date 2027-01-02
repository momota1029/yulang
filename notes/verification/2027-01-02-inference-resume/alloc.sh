mkdir -p "$P/alloc"
cp "$P/bench/compare.py" "$P/alloc/"
python3 -B "$D/alloc.py" "$P" --prepare
sed "s/forward/$variant/g" "$D/alloc.py" >"$P/alloc/count.py"

count_release() {
    python3 -B "$P/alloc/compare.py" --link "$P/plain/release" "$P/bench/$1-alloc"
    time timeout 90 "$P/bench/$1-alloc" --check >"$P/$1.check" 2>"$P/$1.alloc"
    if [[ -f "$P/observe.check" ]]; then cat "$P/$1.check" "$P/$1.check" |cmp - "$P/observe.check"; fi
}
