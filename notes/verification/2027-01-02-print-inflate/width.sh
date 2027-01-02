#!/usr/bin/env bash
# Exercise just the native column reader on a 32-bit target.
set -euo pipefail
d=$(mktemp -d)
trap 'rm -r -- "$d"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$d/src"
cp Cargo.lock "$d/"
sed -n '/^fn column</,/^}/p' crates/yu-core/src/effect/nominal/syntax/script/cache/print.rs > "$d/src/lib.rs"
cd "$d"
export CARGO_TARGET_DIR="$d/target"
cat > Cargo.toml <<'TOML'
[package]
name = "width"
version = "0.1.0"
edition = "2024"
[lib]
crate-type = ["cdylib"]
[dependencies]
postcard = { version = "=1.1.3", default-features = false, features = ["use-std"] }
serde = "=1.0.229"
TOML
cat >> src/lib.rs <<'RS'

#[unsafe(no_mangle)]
pub extern "C" fn check_width() -> u32 {
    assert_eq!(usize::BITS, 32);
    let bad = [0x80, 0x80, 0x80, 0x80, 0x80, 0];
    assert_eq!(postcard::take_from_bytes::<usize>(&bad).unwrap().0, 0);
    assert!(postcard::take_from_bytes::<Vec<Option<u32>>>(&bad).is_err());
    assert!(column::<Option<u32>>(&bad).is_none());
    for prefix in u16::MIN..=u16::MAX {
        let [a, b] = prefix.to_le_bytes();
        let bytes = [a, b, 1, 0, 1, 0x80, 1, 0, 0];
        assert_eq!(
            column::<Option<u32>>(&bytes),
            postcard::take_from_bytes::<Vec<Option<u32>>>(&bytes).ok()
        );
    }
    65536
}
RS
cargo build --target wasm32-unknown-unknown -j1
node -e '
const path = "target/wasm32-unknown-unknown/debug/width.wasm";
const module = new WebAssembly.Module(require("fs").readFileSync(path));
console.log(new WebAssembly.Instance(module, {}).exports.check_width());'
