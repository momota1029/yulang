python3 -B "$D/trace.py" "$P/src" "$P/probe"
python3 -B "$D/gates.py" "$P/src" "$P/probe"
python3 -B "$E/links.py" "$P/src"
(
    cd "$P/src"
    timeout 660 cargo build --locked -p yu-core --features syntax --lib -j3
    python3 -B "$P/probe/compare.py" --link "$P/build/debug" "$P/bench/observe"
    time timeout 170 "$P/bench/observe" --trace >"$P/observe.check" 2>"$P/observe.events"
)
