python3 -B "$E/models.py" "$P/src"
(
    cd "$P/src"
    timeout 640 cargo build --locked -p yu-core --features syntax --lib -j3
    python3 -B "$P/probe/compare.py" --link "$P/build/debug" "$P/bench/more"
    time timeout 170 "$P/bench/more" --trace >"$P/more.check" 2>"$P/more.events"
)
cmp "$P/observe.check" "$P/more.check"
