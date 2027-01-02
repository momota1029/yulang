build_release() {
    timeout 860 cargo build --locked --release -p yu-core --features syntax --lib --target-dir "$P/plain"
    python3 -B "$P/bench/compare.py" --link "$P/plain/release" "$P/bench/$1"
}
