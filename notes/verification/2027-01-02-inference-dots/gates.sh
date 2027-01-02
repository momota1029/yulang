# Run after trace.py in a private archive, with the same library and inputs.
python3 -B "$here/gates.py" "$P/src" "$P/probe"
timeout 600 cargo build --locked -p yu-core --features syntax --lib -j5
python3 -B "$P/probe/compare.py" --link "$P/build/debug" "$P/bench/gates"
time timeout 165 "$P/bench/gates" --trace >"$P/gates.check" 2>"$P/gates.events"
cat "$P/before.check" "$P/before.check" | cmp - "$P/gates.check"
